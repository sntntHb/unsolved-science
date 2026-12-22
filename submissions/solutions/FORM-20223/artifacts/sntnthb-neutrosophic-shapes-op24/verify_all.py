#!/usr/bin/env python3
"""Portable stdlib-only verification suite for Open Problem 24
(Basheer, Ahmad, Ali 2022, DOI 10.54216/jnfs.030204):
Equations of famous geometrical shapes in n-cyclic refined neutrosophic real numbers.
"""
import math
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "CyclicNeutrosophicGeometry.lean"
TOOLCHAIN_FILE = HERE / "lean-toolchain"


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and pathlib.Path(env_lean).is_file():
        return env_lean
    toolchain = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    tc_dir = toolchain.replace("/", "--").replace(":", "---")
    home = pathlib.Path.home()
    for exe_name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / tc_dir / "bin" / exe_name
        if cand.is_file():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate lean executable for toolchain " + toolchain)


def check_banned_tokens() -> None:
    # Construct token patterns dynamically so this verifier itself contains none of them.
    banned_all = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    banned_lean_only = [
        r"\bmac" + r"ro\b",
        r"\bmacro_" + r"rules\b",
        r"\bel" + r"ab\b",
        r"\buns" + r"afe\b",
        r"\bopa" + r"que\b",
        r"^\s*ax" + r"iom\b",
        r"^\s*imp" + r"ort\b",
    ]
    files = list(HERE.glob("*.lean")) + list(HERE.glob("*.py")) + list(HERE.glob("*.md"))
    for path in files:
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned_all:
            if tok.lower() in lower:
                raise AssertionError(f"Banned token found in {path.name}")
        if path.suffix == ".lean":
            for pat in banned_lean_only:
                if re.search(pat, text, flags=re.MULTILINE):
                    raise AssertionError(f"Banned Lean construct ({pat}) found in {path.name}")
    print("[PASS] Zero banned tokens across all .lean, .py, .md files")


def check_lean_build() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        cwd=str(HERE),
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with code {proc.returncode}")
    combined = proc.stdout + "\n" + proc.stderr
    if "warning:" in combined.lower() or "error:" in combined.lower():
        print(combined)
        raise AssertionError("Lean produced warnings or errors")

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [ln.strip() for ln in proc.stdout.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    if len(axiom_lines) < 11:
        raise AssertionError(f"Expected 11 axiom reports, got {len(axiom_lines)}")
    for ln in axiom_lines:
        if "depends on axioms:" in ln:
            m = re.search(r"\[(.*?)\]", ln)
            if not m:
                raise AssertionError(f"Could not parse axioms line: {ln}")
            axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
            if not axioms.issubset(allowed):
                raise AssertionError(f"Non-standard axioms detected: {axioms - allowed}")
    line_count = len(LEAN_FILE.read_text(encoding="utf-8").splitlines())
    print(f"[PASS] Lean 4 v4.36.0 compiled {LEAN_FILE.name} ({line_count} lines) with 0 errors, 0 warnings, standard axioms only")


# --- Independent numerical verification of all theorems in R_n(I) ---

def rn_add(x, y):
    return (x[0] + y[0], [a + b for a, b in zip(x[1], y[1])])


def rn_sub(x, y):
    return (x[0] - y[0], [a - b for a, b in zip(x[1], y[1])])


def rn_mul(x, y):
    a0, a = x
    b0, b = y
    n = len(a)
    c = [0.0] * n
    for k in range(n):
        s = a0 * b[k] + a[k] * b0
        for i in range(n):
            s += a[i] * b[(k - i) % n]
        c[k] = s
    return (a0 * b0, c)


def rn_one(n):
    return (1.0, [0.0] * n)


def rn_close(x, y, tol=1e-8):
    return abs(x[0] - y[0]) <= tol and all(abs(a - b) <= tol for a, b in zip(x[1], y[1]))


def cslots(n):
    return (n - 1) // 2


def rslots(n):
    return 3 if n % 2 == 0 else 2


def dft_forward(x):
    a0, a = x
    n = len(a)
    b = [a0 + a[0]] + list(a[1:])
    r_free = a0
    r_plus = sum(b)
    r_minus = sum(((-1) ** j) * b[j] for j in range(n)) if n % 2 == 0 else None
    zs = []
    for k in range(1, cslots(n) + 1):
        u = sum(b[j] * math.cos(2.0 * math.pi * k * j / n) for j in range(n))
        v = sum(b[j] * math.sin(2.0 * math.pi * k * j / n) for j in range(n))
        zs.append(complex(u, v))
    return (r_free, r_plus, r_minus, zs)


def dft_inverse(spec, n):
    r_free, r_plus, r_minus, zs = spec
    b = []
    for j in range(n):
        val = r_plus
        if n % 2 == 0:
            val += ((-1) ** j) * r_minus
        for idx, z in enumerate(zs):
            k = idx + 1
            val += 2.0 * (z.real * math.cos(2.0 * math.pi * k * j / n)
                          + z.imag * math.sin(2.0 * math.pi * k * j / n))
        b.append(val / n)
    return (r_free, [b[0] - r_free] + b[1:])


def spec_mul(s1, s2):
    rm = None if s1[2] is None else s1[2] * s2[2]
    return (s1[0] * s2[0], s1[1] * s2[1], rm, [z1 * z2 for z1, z2 in zip(s1[3], s2[3])])


def spec_inv(s):
    rm = None if s[2] is None else 1.0 / s[2]
    return (1.0 / s[0], 1.0 / s[1], rm, [1.0 / z for z in s[3]])


def check_numerical_theorems() -> None:
    rng = random.Random(2026)

    for n in range(1, 13):
        assert rslots(n) + 2 * cslots(n) == n + 1

        # 1. Split-cyclic & DFT isomorphism + multiplication homomorphism
        for _ in range(15):
            x = (rng.uniform(-2, 2), [rng.uniform(-2, 2) for _ in range(n)])
            y = (rng.uniform(-2, 2), [rng.uniform(-2, 2) for _ in range(n)])
            sx = dft_forward(x)
            sy = dft_forward(y)
            assert rn_close(dft_inverse(sx, n), x)
            assert rn_close(dft_inverse(spec_mul(sx, sy), n), rn_mul(x, y))

        # 2. Cramer's rule unique line intersection
        def rand_unit():
            while True:
                v = (rng.uniform(-2, 2), [rng.uniform(-2, 2) for _ in range(n)])
                sv = dft_forward(v)
                if (abs(sv[0]) > 0.2 and abs(sv[1]) > 0.2 and
                        (sv[2] is None or abs(sv[2]) > 0.2) and
                        all(abs(z) > 0.2 for z in sv[3])):
                    return v

        A1, B1, C1 = rand_unit(), rand_unit(), rand_unit()
        A2, B2, C2 = rand_unit(), rand_unit(), rand_unit()
        det = rn_sub(rn_mul(A1, B2), rn_mul(A2, B1))
        sdet = dft_forward(det)
        if (abs(sdet[0]) > 1e-3 and abs(sdet[1]) > 1e-3 and
                (sdet[2] is None or abs(sdet[2]) > 1e-3) and
                all(abs(z) > 1e-3 for z in sdet[3])):
            U = dft_inverse(spec_inv(sdet), n)
            X = rn_mul(rn_sub(rn_mul(C1, B2), rn_mul(C2, B1)), U)
            Y = rn_mul(rn_sub(rn_mul(A1, C2), rn_mul(A2, C1)), U)
            assert rn_close(rn_add(rn_mul(A1, X), rn_mul(B1, Y)), C1)
            assert rn_close(rn_add(rn_mul(A2, X), rn_mul(B2, Y)), C2)

        # 3. Circle existence criterion (negative complex components still have solutions!)
        if cslots(n) >= 1:
            sD = (4.0, 9.0, 16.0 if n % 2 == 0 else None,
                  [complex(-5.0, 3.0)] * cslots(n))
            D = dft_inverse(sD, n)
            sX = (2.0, 3.0, 4.0 if n % 2 == 0 else None,
                  [0.5 * (1.0 + z) for z in sD[3]])
            sY = (0.0, 0.0, 0.0 if n % 2 == 0 else None,
                  [-0.5j * (1.0 - z) for z in sD[3]])
            X = dft_inverse(sX, n)
            Y = dft_inverse(sY, n)
            assert rn_close(rn_add(rn_mul(X, X), rn_mul(Y, Y)), D)

        # 4. Boundedness dichotomy: n in {1, 2} bounded vs n >= 3 unbounded
        if n == 1:
            for _ in range(50):
                t0, t1 = rng.uniform(0, 2 * math.pi), rng.uniform(0, 2 * math.pi)
                X = dft_inverse((math.cos(t0), math.cos(t1), None, []), 1)
                Y = dft_inverse((math.sin(t0), math.sin(t1), None, []), 1)
                assert rn_close(rn_add(rn_mul(X, X), rn_mul(Y, Y)), rn_one(1))
                assert abs(X[0]) <= 1.0 + 1e-9 and abs(X[1][0]) <= 2.0 + 1e-9
        elif n == 2:
            for _ in range(50):
                t0, t1, t2 = (rng.uniform(0, 2 * math.pi) for _ in range(3))
                X = dft_inverse((math.cos(t0), math.cos(t1), math.cos(t2), []), 2)
                Y = dft_inverse((math.sin(t0), math.sin(t1), math.sin(t2), []), 2)
                assert rn_close(rn_add(rn_mul(X, X), rn_mul(Y, Y)), rn_one(2))
                assert abs(X[0]) <= 1.0 + 1e-9
                assert abs(X[1][0]) <= 2.0 + 1e-9
                assert abs(X[1][1]) <= 1.0 + 1e-9
        else:
            for M in [10.0, 100.0, 1000.0]:
                t = n * M + 3.0
                ch = 0.5 * (t + 1.0 / t)
                sh = 0.5 * (t - 1.0 / t)
                sX = (1.0, 1.0, 1.0 if n % 2 == 0 else None,
                      [complex(ch, 0.0)] + [complex(1.0, 0.0)] * (cslots(n) - 1))
                sY = (0.0, 0.0, 0.0 if n % 2 == 0 else None,
                      [complex(0.0, sh)] + [complex(0.0, 0.0)] * (cslots(n) - 1))
                X = dft_inverse(sX, n)
                Y = dft_inverse(sY, n)
                assert rn_close(rn_add(rn_mul(X, X), rn_mul(Y, Y)), rn_one(n), tol=1e-6)
                expected_a0_cyc = (t + 1.0 / t - 2.0) / n
                assert abs(X[1][0] - expected_a0_cyc) < 1e-8
                assert X[1][0] > M

    print("[PASS] Numerical verification passed across n = 1..12 (DFT iso, Cramer, circles/spheres, dichotomy)")


def main() -> None:
    check_banned_tokens()
    check_lean_build()
    check_numerical_theorems()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
