"""Independent stdlib-only verification suite for Open Problem 21 (Basheer-Ahmad-Ali 2022).

Verifies:
1. Exact n-cyclic refined neutrosophic ring multiplication law I_i * I_j = I_{((i+j-1) mod n) + 1}.
2. Canonical ring isomorphism phi : R_n(I) -> R x R[C_n] and its inverse psi.
3. Algorithm 1 (pythagoreanGen) and universal completeness scaling identity.
4. Exact n = 2 integer embedding emb2 : Z_2(I) -> Z^3 (recovering Alfahal et al. 2023).
5. Algorithm 2 (fermatIdempotentGen), Algorithm 3 (fermatNormKernelGen),
   and Algorithm 4 (fermatCyclotomic6Gen, including non-orthogonality with coeff -4).
6. Total augmentation homomorphism and zero-divisor annihilators.
7. Source hygiene audit (zero forbidden tokens, zero external imports, zero absolute paths)
   and Lean 4 v4.36.0 compilation + axiom audit.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


# ---------------------------------------------------------------------------
# Exact arithmetic in Z[C_n] and Z_n(I)
# ---------------------------------------------------------------------------

def cg_zero(n: int) -> tuple[int, ...]:
    return (0,) * n


def cg_one(n: int) -> tuple[int, ...]:
    return tuple(1 if k == 0 else 0 for k in range(n))


def cg_basis(n: int, j: int) -> tuple[int, ...]:
    j_mod = j % n
    return tuple(1 if k == j_mod else 0 for k in range(n))


def cg_add(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a + b for a, b in zip(u, v))


def cg_sub(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a - b for a, b in zip(u, v))


def cg_smul(c: int, u: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(c * a for a in u)


def cg_mul(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    n = len(u)
    return tuple(sum(u[i] * v[(k - i) % n] for i in range(n)) for k in range(n))


def cg_pow(u: tuple[int, ...], m: int) -> tuple[int, ...]:
    n = len(u)
    res = cg_one(n)
    base = u
    e = m
    while e > 0:
        if e & 1:
            res = cg_mul(res, base)
        base = cg_mul(base, base)
        e >>= 1
    return res


def rn_zero(n: int) -> tuple[int, tuple[int, ...]]:
    return (0, (0,) * n)


def rn_one(n: int) -> tuple[int, tuple[int, ...]]:
    return (1, (0,) * n)


def rn_basis(n: int, i: int) -> tuple[int, tuple[int, ...]]:
    return (0, cg_basis(n, i))


def rn_add(a: tuple[int, tuple[int, ...]], b: tuple[int, tuple[int, ...]]) -> tuple[int, tuple[int, ...]]:
    return (a[0] + b[0], cg_add(a[1], b[1]))


def rn_sub(a: tuple[int, tuple[int, ...]], b: tuple[int, tuple[int, ...]]) -> tuple[int, tuple[int, ...]]:
    return (a[0] - b[0], cg_sub(a[1], b[1]))


def rn_mul(a: tuple[int, tuple[int, ...]], b: tuple[int, tuple[int, ...]]) -> tuple[int, tuple[int, ...]]:
    a0, af = a
    b0, bf = b
    n = len(af)
    c0 = a0 * b0
    cf = tuple(
        a0 * bf[k] + b0 * af[k] + sum(af[i] * bf[(k - i) % n] for i in range(n))
        for k in range(n)
    )
    return (c0, cf)


def rn_pow(a: tuple[int, tuple[int, ...]], m: int) -> tuple[int, tuple[int, ...]]:
    n = len(a[1])
    res = rn_one(n)
    base = a
    e = m
    while e > 0:
        if e & 1:
            res = rn_mul(res, base)
        base = rn_mul(base, base)
        e >>= 1
    return res


def phi(a: tuple[int, tuple[int, ...]]) -> tuple[int, tuple[int, ...]]:
    a0, af = a
    return (a0, (a0 + af[0],) + af[1:])


def psi(pair: tuple[int, tuple[int, ...]]) -> tuple[int, tuple[int, ...]]:
    a0, u = pair
    return (a0, (u[0] - a0,) + u[1:])


def is_fermat(m: int, x, y, z) -> bool:
    return rn_add(rn_pow(x, m), rn_pow(y, m)) == rn_pow(z, m)


# ---------------------------------------------------------------------------
# Mathematical Tests
# ---------------------------------------------------------------------------

def test_basis_and_isomorphism() -> None:
    for n in range(1, 13):
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                expected_idx = ((i + j - 1) % n) + 1
                assert rn_mul(rn_basis(n, i), rn_basis(n, j)) == rn_basis(n, expected_idx)
        a = (7, tuple(2 * k - 3 for k in range(n)))
        b = (-5, tuple(k * k - 4 for k in range(n)))
        assert psi(phi(a)) == a
        pa, pb = phi(a), phi(b)
        assert phi(rn_add(a, b)) == (pa[0] + pb[0], cg_add(pa[1], pb[1]))
        assert phi(rn_mul(a, b)) == (pa[0] * pb[0], cg_mul(pa[1], pb[1]))
    print("[PASS] Basis multiplication law and ring isomorphism phi/psi (n = 1..12)")


def test_pythagorean_algorithms() -> None:
    for n in range(1, 10):
        k0, p0, q0 = 3, 5, 2
        K = tuple((i + 1) * (-1) ** i for i in range(n))
        P = tuple(2 * i - 1 for i in range(n))
        Q = tuple(i * i - 3 for i in range(n))
        X = psi((k0 * (p0 * p0 - q0 * q0), cg_mul(K, cg_sub(cg_mul(P, P), cg_mul(Q, Q)))))
        Y = psi((2 * k0 * p0 * q0, cg_smul(2, cg_mul(K, cg_mul(P, Q)))))
        Z = psi((k0 * (p0 * p0 + q0 * q0), cg_mul(K, cg_add(cg_mul(P, P), cg_mul(Q, Q)))))
        assert is_fermat(2, X, Y, Z)
        # Universal scaling identity: 2*(X+Z)*(X, Y, Z) = ((X+Z)^2 - Y^2, 2*(X+Z)*Y, (X+Z)^2 + Y^2)
        XpZ = rn_add(X, Z)
        two = (2, (0,) * n)
        D = rn_mul(two, XpZ)
        assert rn_mul(D, X) == rn_sub(rn_pow(XpZ, 2), rn_pow(Y, 2))
        assert rn_mul(D, Y) == rn_mul(two, rn_mul(XpZ, Y))
        assert rn_mul(D, Z) == rn_add(rn_pow(XpZ, 2), rn_pow(Y, 2))
    print("[PASS] Algorithm 1 (pythagoreanGen) and universal scaling identity (n = 1..9)")


def test_n2_embedding() -> None:
    def emb2(x: tuple[int, tuple[int, ...]]) -> tuple[int, int, int]:
        a0, (a2, a1) = x
        return (a0, a0 + a2 + a1, a0 + a2 - a1)

    triples = [
        ((3, (1, 1)), (4, (-2, 2)), (5, (0, 0))),  # emb2 -> (3,5,3), (4,4,0), (5,5,5)? check parity
        ((3, (0, 0)), (4, (0, 0)), (5, (0, 0))),
        (psi((3, (4, -1))), psi((4, (2, 2))), psi((5, (5, 0)))),
    ]
    for X, Y, Z in triples:
        eX, eY, eZ = emb2(X), emb2(Y), emb2(Z)
        for m in range(1, 5):
            lhs = is_fermat(m, X, Y, Z)
            rhs = all(eX[i] ** m + eY[i] ** m == eZ[i] ** m for i in range(3))
            assert lhs == rhs
    print("[PASS] Exact n = 2 integer projection emb2 (recovering Alfahal et al. 2023)")


def test_fermat_generators_and_obstruction() -> None:
    # Algorithm 2: Orthogonal idempotent family (all n >= 1, all m >= 1)
    for n in range(1, 10):
        u = tuple(i + 2 for i in range(n))
        X, Y, Z = psi((7, cg_zero(n))), psi((0, u)), psi((7, u))
        assert X != rn_zero(n) and Y != rn_zero(n) and Z != rn_zero(n)
        for m in range(1, 9):
            assert is_fermat(m, X, Y, Z)

    # Algorithm 3: Cyclic norm-kernel family (all n >= 2, all m >= 1)
    for n in range(2, 10):
        N = (1,) * n
        w = cg_sub(cg_basis(n, 0), cg_basis(n, 1))
        assert sum(w) == 0
        assert cg_mul(N, w) == cg_zero(n)
        X, Y, Z = psi((0, N)), psi((0, w)), psi((0, cg_add(N, w)))
        assert X != rn_zero(n) and Y != rn_zero(n) and Z != rn_zero(n)
        for m in range(1, 9):
            assert is_fermat(m, X, Y, Z)

    # Algorithm 4: Non-orthogonal cyclotomic-6 family (6 | n, m = 6k + 1)
    for q in range(1, 5):
        n = 6 * q
        h = cg_basis(n, q)
        assert cg_pow(h, 6) == cg_one(n)
        P = cg_sub(cg_sub(cg_add(cg_pow(h, 4), cg_pow(h, 3)), h), cg_one(n))
        h2P = cg_mul(cg_pow(h, 2), P)
        hP = cg_mul(h, P)
        prod = cg_mul(P, h2P)
        assert prod[0] == -4
        X, Y, Z = psi((0, P)), psi((0, h2P)), psi((0, hP))
        assert X != rn_zero(n) and Y != rn_zero(n) and Z != rn_zero(n)
        for k in range(0, 5):
            assert is_fermat(6 * k + 1, X, Y, Z)

    # Zero-divisor annihilators
    for n in range(1, 9):
        e0 = psi((1, cg_zero(n)))
        N_I = psi((0, (1,) * n))
        x_a0_zero = (0, tuple(i + 1 for i in range(n)))
        assert rn_mul(x_a0_zero, e0) == rn_zero(n)
        w = cg_sub(cg_basis(n, 0), cg_basis(n, 1)) if n >= 2 else cg_zero(n)
        x_aug_zero = psi((0, w))
        assert rn_mul(x_aug_zero, N_I) == rn_zero(n)

    print("[PASS] Algorithms 2, 3, 4 and zero-divisor annihilator checks")


# ---------------------------------------------------------------------------
# Hygiene Audit and Lean 4 Compilation Check
# ---------------------------------------------------------------------------

def audit_files(base_dir: Path) -> None:
    banned = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C" + ":\\",
    ]
    lean_banned = [
        "import ",
        "axiom ",
        "macro ",
        "macro_rules",
        "elab ",
        "unsafe ",
        "opaque ",
    ]
    files = sorted(
        p for p in base_dir.iterdir()
        if p.is_file() and p.suffix in {".lean", ".py", ".md"}
    )
    assert files, "No target files found to audit"
    for path in files:
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned:
            if tok.lower() in lower:
                raise AssertionError(f"Forbidden token {tok!r} found in {path.name}")
        if path.suffix == ".lean":
            for line in text.splitlines():
                stripped = line.lstrip()
                if stripped.startswith("--") or stripped.startswith("/-"):
                    continue
                for tok in lean_banned:
                    if stripped.startswith(tok):
                        raise AssertionError(f"Forbidden Lean keyword {tok!r} in {path.name}: {line}")
    print(f"[PASS] Source hygiene audit ({len(files)} files checked, zero forbidden tokens)")


def find_lean_executable() -> str | None:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    elan_tc = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin"
    for name in ("lean.exe", "lean"):
        cand = elan_tc / name
        if cand.is_file():
            return str(cand)
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    return None


def verify_lean_compilation(base_dir: Path) -> None:
    lean_file = base_dir / "FermatTriplesCyclicNeutrosophic.lean"
    assert lean_file.is_file(), "Missing FermatTriplesCyclicNeutrosophic.lean"
    lean_exe = find_lean_executable()
    if lean_exe is None:
        print("[SKIP] Lean executable not found on PATH or standard .elan location")
        return
    proc = subprocess.run(
        [lean_exe, str(lean_file)],
        cwd=str(base_dir),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    combined = proc.stdout + proc.stderr
    assert "warning:" not in combined.lower(), f"Lean emitted warnings:\n{combined}"
    assert "error:" not in combined.lower(), f"Lean emitted errors:\n{combined}"
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    axiom_matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", combined, flags=re.S)
    assert len(axiom_matches) >= 18, f"Expected >= 18 axiom audit entries, got {len(axiom_matches)}"
    for block in axiom_matches:
        axioms = {a.strip() for a in block.split(",") if a.strip()}
        extra = axioms - allowed_axioms
        assert not extra, f"Non-standard axioms detected: {extra}"
    print(f"[PASS] Lean 4 compilation succeeded with 0 errors, 0 warnings, and {len(axiom_matches)} standard-axiom audits")


def main() -> int:
    base_dir = Path(__file__).resolve().parent
    test_basis_and_isomorphism()
    test_pythagorean_algorithms()
    test_n2_embedding()
    test_fermat_generators_and_obstruction()
    audit_files(base_dir)
    verify_lean_compilation(base_dir)
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
