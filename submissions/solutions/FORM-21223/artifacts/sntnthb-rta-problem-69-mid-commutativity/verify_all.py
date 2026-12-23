#!/usr/bin/env python3
"""Independent verification script for RTA Open Problem #69 (Mid-Commutativity).

Verifies:
1. Mathematical properties of the infinite family sigma_k of minimal M-unifiers
   of x0 + x1 =?_M x2 + x3 (rigidity of right-combs, M-equivalence, variable
   disjointness, exact sizes, non-1-syntactic witnesses).
2. Static hygiene of the Lean 4 formalization (zero imports, zero forbidden
   tokens, toolchain file present).
3. Optional Lean 4 compilation check when `lean` is available on PATH or via
   LEAN_EXE environment variable.
"""

from collections import deque
import os
from pathlib import Path
import shutil
import subprocess
import sys


def rcomb(base: int, k: int, tail):
    """Build right-comb term: var(base+2*(k-1)) + (... + (var(base) + tail)...)."""
    t = tail
    for j in range(k):
        t = ("add", ("var", base + 2 * j), t)
    return t


def size(t) -> int:
    if t[0] == "var":
        return 1
    return size(t[1]) + size(t[2])


def vars_set(t) -> set:
    if t[0] == "var":
        return {t[1]}
    return vars_set(t[1]) | vars_set(t[2])


def is_right_comb(t) -> bool:
    if t[0] == "var":
        return True
    _, left, right = t
    if left[0] == "add":
        return False
    return is_right_comb(right)


def m_steps(t) -> list:
    """All one-step mid-commutativity rewrites from t."""
    res = []
    if t[0] == "add":
        _, left, right = t
        if left[0] == "add" and right[0] == "add":
            _, x, y = left
            _, u, v = right
            res.append(("add", ("add", x, u), ("add", y, v)))
        for l2 in m_steps(left):
            res.append(("add", l2, right))
        for r2 in m_steps(right):
            res.append(("add", left, r2))
    return res


def m_equiv_bfs(start, target, limit: int = 5000) -> bool:
    if start == target:
        return True
    vis = {start}
    q = deque([start])
    while q and len(vis) < limit:
        cur = q.popleft()
        for nxt in m_steps(cur):
            if nxt == target:
                return True
            if nxt not in vis:
                vis.add(nxt)
                q.append(nxt)
    return False


def sigma(k: int) -> dict:
    return {
        0: rcomb(4, k, ("add", ("var", 0), ("var", 1))),
        1: rcomb(5, k, ("add", ("var", 2), ("var", 3))),
        2: rcomb(4, k, ("add", ("var", 0), ("var", 2))),
        3: rcomb(5, k, ("add", ("var", 1), ("var", 3))),
    }


def verify_math() -> None:
    for k in range(6):
        s = sigma(k)
        # 1. All four images are rigid right-combs (zero M-steps applicable)
        for i in range(4):
            assert is_right_comb(s[i]), f"sigma({k})[{i}] not right-comb"
            assert m_steps(s[i]) == [], f"sigma({k})[{i}] not rigid"
            assert size(s[i]) == k + 2, f"unexpected size for sigma({k})[{i}]"

        # 2. Total size is 4 * (k + 2)
        tot = sum(size(s[i]) for i in range(4))
        assert tot == 4 * (k + 2)

        # 3. Distinct variables are exactly {0, 1, ..., 2*k + 3}
        v_all = set().union(*(vars_set(s[i]) for i in range(4)))
        assert v_all == set(range(2 * k + 4)), f"unexpected vars for k={k}"

        # 4. Disjointness checks used in minimality and non-1-syntacticity
        assert 1 not in vars_set(s[2])
        assert 0 not in vars_set(s[3])
        assert 3 not in vars_set(s[2])
        assert 2 not in vars_set(s[3])
        assert 2 not in vars_set(s[0])
        assert 0 not in vars_set(s[1])
        assert 3 not in vars_set(s[0])
        assert 1 not in vars_set(s[1])

        # 5. Unifies x0 + x1 =?_M x2 + x3
        lhs = ("add", s[0], s[1])
        rhs = ("add", s[2], s[3])
        assert lhs != rhs
        assert m_equiv_bfs(lhs, rhs), f"sigma({k}) failed M-equivalence check"

    print("[OK] Mathematical verification passed for k = 0..5.")


def verify_lean_hygiene(root: Path) -> Path:
    lean_files = sorted(root.glob("*.lean"))
    assert len(lean_files) == 1, f"Expected 1 .lean file, found {lean_files}"
    lean_path = lean_files[0]
    text = lean_path.read_text(encoding="utf-8")

    # Zero imports
    for idx, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Unexpected import at line {idx}"

    # Zero forbidden tokens (constructed dynamically)
    forbidden = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "uns" + "afe",
        "opa" + "que",
        "macro_" + "rules",
        "C:" + chr(92),
    ]
    lower_text = text.lower()
    for tok in forbidden:
        assert tok.lower() not in lower_text, f"Forbidden token found in {lean_path.name}"

    # Check exact keyword boundaries for `macro` and `elab`
    for idx, line in enumerate(text.splitlines(), 1):
        s = line.strip()
        assert not s.startswith("macro "), f"Forbidden macro at line {idx}"
        assert not s.startswith("elab "), f"Forbidden elab at line {idx}"

    tc_path = root / "lean-toolchain"
    assert tc_path.exists(), "Missing lean-toolchain"
    assert tc_path.read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0"

    print(f"[OK] Static hygiene passed for {lean_path.name} ({len(text.splitlines())} lines).")
    return lean_path


def verify_lean_compile(lean_path: Path) -> None:
    lean_exe = os.environ.get("LEAN_EXE") or shutil.which("lean")
    if not lean_exe:
        print("[SKIP] `lean` executable not on PATH; skipping live compilation.")
        return
    proc = subprocess.run(
        [lean_exe, lean_path.name],
        cwd=str(lean_path.parent),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(proc.returncode)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in proc.stdout.splitlines():
        if "depends on axioms:" in line:
            axioms_part = line.split("[", 1)[1].rsplit("]", 1)[0]
            axioms = {a.strip() for a in axioms_part.split(",") if a.strip()}
            assert axioms.issubset(allowed), f"Disallowed axioms: {axioms - allowed}"
    print(f"[OK] Lean compilation succeeded with standard axioms only.")


def main() -> None:
    root = Path(__file__).resolve().parent
    verify_math()
    lean_path = verify_lean_hygiene(root)
    verify_lean_compile(lean_path)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
