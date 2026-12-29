#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:$PATH"

PYTHON_BIN="${PYTHON_BIN:-/opt/homebrew/bin/python3.12}"
if [ ! -x "$PYTHON_BIN" ]; then
  PYTHON_BIN="$(command -v python3)"
fi

TECTONIC_BIN="${TECTONIC_BIN:-/opt/homebrew/bin/tectonic}"
if [ ! -x "$TECTONIC_BIN" ]; then
  TECTONIC_BIN="$(command -v tectonic)"
fi

echo "================================================================"
echo "1. Deterministic Python Quantitative Verifier (11 gates)"
echo "================================================================"
"$PYTHON_BIN" -W error "$ROOT_DIR/scripts/verify_quackenbush.py"

echo ""
echo "================================================================"
echo "2. Lean 4 Source Hygiene & Module Header Audit"
echo "================================================================"
"$PYTHON_BIN" - "$ROOT_DIR/lean" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
files = sorted(p for p in root.rglob("*.lean") if ".lake" not in p.parts)
bad = []
total_lines = 0
lib_lines = 0
lib_decls = 0

for p in files:
    rel = p.relative_to(root)
    lines = p.read_text().splitlines()
    total_lines += len(lines)
    if not lines or lines[0].strip() != "module":
        bad.append(f"MISSING module header: {rel}")

    code_lines = []
    in_block = False
    for ln in lines:
        s = ln
        if in_block:
            if "-/" in s:
                s = s.split("-/", 1)[1]
                in_block = False
            else:
                continue
        while "/-" in s:
            before, after = s.split("/-", 1)
            if "-/" in after:
                s = before + after.split("-/", 1)[1]
            else:
                s = before
                in_block = True
                break
        if "--" in s:
            s = s.split("--", 1)[0]
        code_lines.append(s)
    code = "\n".join(code_lines)

    for tok in ["native_decide", "admit", "unsafe"]:
        if re.search(rf"\b{tok}\b", code):
            bad.append(f"FORBIDDEN {tok} in {rel}")
    if re.search(r"^\s*(?:private\s+|public\s+)?axiom\b", code, re.M):
        bad.append(f"FORBIDDEN axiom in {rel}")

    sorries = re.findall(r"\bsorry\b", code)
    if rel.name == "StsSubsystemsChallenge.lean":
        if len(sorries) != 7:
            bad.append(f"Expected 7 sorries in StsSubsystemsChallenge.lean, found {len(sorries)}")
    elif sorries:
        bad.append(f"FORBIDDEN sorry in {rel}: {len(sorries)}")

    decls = len(re.findall(r"^\s*(?:private\s+|public\s+|protected\s+)?(?:theorem|lemma)\b", code, re.M))
    if rel.parts[0] == "StsSubsystems":
        lib_lines += len(lines)
        lib_decls += decls

print(f"Scanned {len(files)} Lean files ({total_lines} total lines; StsSubsystems/**: {lib_lines} lines, {lib_decls} theorem/lemma decls).")
if bad:
    for item in bad:
        print(f"  ERROR: {item}")
    sys.exit(1)
print("HYGIENE PASS: 100% module headers, 0 sorry outside Challenge, 0 native_decide/axiom/admit/unsafe.")
PY

echo ""
echo "================================================================"
echo "3. Lean 4.37.0 Build (--wfail) & Challenge Specification Build"
echo "================================================================"
(
  cd "$ROOT_DIR/lean"
  LEAN_NUM_THREADS=2 lake build --wfail StsSubsystems StsSubsystemsSolution StsSubsystemsAudit
  LEAN_NUM_THREADS=2 lake build StsSubsystemsChallenge
)

echo ""
echo "================================================================"
echo "4. Guarded Axiom Audit (StsSubsystemsAudit.lean)"
echo "================================================================"
(
  cd "$ROOT_DIR/lean"
  lake env lean StsSubsystemsAudit.lean
  echo "StsSubsystemsAudit.lean PASS (17/17 #guard_msgs axiom checks)."
)

echo ""
echo "================================================================"
echo "5. KernelComparator (Positive & Negative Control)"
echo "================================================================"
(
  cd "$ROOT_DIR/lean"
  lake env lean --run scripts/KernelComparator.lean comparator.json
  TMP_NEG="$(mktemp /tmp/sts_subsystems_neg_XXXXXX.json)"
  trap 'rm -f "$TMP_NEG"' EXIT
  "$PYTHON_BIN" -c 'import json, sys; d=json.load(open("comparator.json")); d["solution_module"]=d["challenge_module"]; json.dump(d, open(sys.argv[1],"w"))' "$TMP_NEG"
  if lake env lean --run scripts/KernelComparator.lean "$TMP_NEG" >/dev/null 2>&1; then
    echo "ERROR: Negative control unexpectedly passed!"
    exit 1
  else
    echo "NEGATIVE CONTROL PASS: KernelComparator rejected self-comparison."
  fi
)

echo ""
echo "================================================================"
echo "6. Independent Kernel Replay (leanchecker, 1 thread)"
echo "================================================================"
(
  cd "$ROOT_DIR/lean"
  LEAN_NUM_THREADS=1 lake env leanchecker StsSubsystemsSolution
  LEAN_NUM_THREADS=1 lake env leanchecker StsSubsystems
  LEAN_NUM_THREADS=1 lake env leanchecker StsSubsystemsAudit
  echo "leanchecker PASS on StsSubsystemsSolution, StsSubsystems, StsSubsystemsAudit."
)

echo ""
echo "================================================================"
echo "7. LaTeX Manuscript Compilation (tectonic)"
echo "================================================================"
(
  cd "$ROOT_DIR/paper"
  "$TECTONIC_BIN" --chatter=default paper.tex
)

echo ""
echo "================================================================"
echo "ALL 7 VERIFICATION GATES PASSED!"
echo "================================================================"
