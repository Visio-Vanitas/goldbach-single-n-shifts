#!/usr/bin/env python3
"""
Standalone integrity & TCB audit for goldbach-single-n-shifts.

Checks:
1. All Lean files under lean/ have ZERO forbidden TCB tokens
   (sorry, admit, native_decide, axiom, unsafe, implemented_by, @[extern]).
2. Complete import closure: every non-Mathlib import resolves locally under lean/
   (zero ResearchSupport, zero grh-lean, zero missing modules).
3. Exact SHA-256 verification of all 8 route entry files against
   tasks/verified-closure-manifest.json.
4. Optional `--lean`: runs `lake build VerifyAll` and verifies that every exported
   theorem depends ONLY on standard Lean axioms [propext, Classical.choice, Quot.sound].
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.path.join(ROOT, "lean")
MANIFEST_PATH = os.path.join(ROOT, "tasks", "verified-closure-manifest.json")

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom_decl", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.M)),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"implemented_by")),
    ("extern_attr", re.compile(r"@\[\s*extern\b")),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove nested /- ... -/ block comments, -- line comments, and string literals."""
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i : i + 2] == "/-":
                block_depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def audit_static() -> bool:
    lean_files = []
    for dp, _, fn in os.walk(LEAN_DIR):
        for f in sorted(fn):
            if f.endswith(".lean"):
                lean_files.append(os.path.join(dp, f))
    lean_files.sort()

    local_mods = set()
    for p in lean_files:
        rel = os.path.relpath(p, LEAN_DIR)
        local_mods.add(rel[:-5].replace(os.sep, "."))

    total_lines = 0
    total_bytes = 0
    tcb_hits = []
    external_imports = []

    for p in lean_files:
        rel = os.path.relpath(p, LEAN_DIR)
        raw = open(p, "rb").read()
        total_bytes += len(raw)
        txt = raw.decode("utf-8")
        total_lines += txt.count("\n") + (0 if txt.endswith("\n") else 1)
        code = strip_lean_comments_and_strings(txt)

        for label, pat in FORBIDDEN_PATTERNS:
            if pat.search(code):
                tcb_hits.append((rel, label))

        for imp in re.findall(r"^\s*import\s+([A-Za-z0-9_.']+)", code, re.M):
            if imp == "Mathlib" or imp.startswith("Mathlib.") or imp.startswith("Init.") or imp.startswith("Std.") or imp.startswith("Lean."):
                continue
            if imp not in local_mods:
                external_imports.append((rel, imp))

    print(f"[1/3] Scanned {len(lean_files)} Lean files ({total_lines:,} lines, {total_bytes:,} bytes)")
    print(f"      Forbidden TCB token hits: {len(tcb_hits)}")
    if tcb_hits:
        for rel, label in tcb_hits:
            print(f"      ERROR: {rel} contains {label}")
    print(f"      Unresolved/non-Mathlib imports: {len(external_imports)}")
    if external_imports:
        for rel, imp in external_imports:
            print(f"      ERROR: {rel} imports external module {imp}")

    manifest = json.load(open(MANIFEST_PATH))
    sha_mismatches = []
    for entry in manifest:
        entry_path = os.path.join(ROOT, entry["entry_file"])
        if not os.path.exists(entry_path):
            sha_mismatches.append((entry["id"], "MISSING", entry["entry_sha256"]))
            continue
        actual = hashlib.sha256(open(entry_path, "rb").read()).hexdigest()
        if actual != entry["entry_sha256"]:
            sha_mismatches.append((entry["id"], actual, entry["entry_sha256"]))

    print(f"[2/3] Verified {len(manifest)}/{len(manifest)} entry SHA-256 digests against verified-closure-manifest.json")
    print(f"      SHA-256 mismatches: {len(sha_mismatches)}")
    for item in sha_mismatches:
        print(f"      ERROR: {item}")

    ok = (not tcb_hits) and (not external_imports) and (not sha_mismatches)
    print(f"[3/3] Static TCB & provenance check: {'PASS' if ok else 'FAIL'}")
    return ok


def audit_lean() -> bool:
    print("[Lean] Running `lake build VerifyAll`...")
    p = subprocess.run(["lake", "build", "VerifyAll"], cwd=ROOT, capture_output=True, text=True)
    output = p.stdout + "\n" + p.stderr
    print(output)
    if p.returncode != 0:
        print("[Lean] FAIL: lake build exited with", p.returncode)
        return False
    bad = []
    checked = 0
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output, re.S):
        checked += 1
        thm, ax_str = m.group(1), m.group(2)
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        extra = axs - ALLOWED_AXIOMS
        if extra:
            bad.append((thm, sorted(extra)))
    if checked == 0:
        print("[Lean] FAIL: no #print axioms lines observed in output.")
        return False
    if bad:
        print("[Lean] FAIL: disallowed axioms detected:", bad)
        return False
    print(f"[Lean] PASS: all {checked} printed theorems depend strictly on standard axioms.")
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", action="store_true", help="Also run `lake build VerifyAll` and check #print axioms")
    args = ap.parse_args()
    ok = audit_static()
    if ok and args.lean:
        ok = audit_lean()
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
