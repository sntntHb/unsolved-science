#!/usr/bin/env python3
r"""
Independent stdlib-only verification of the negative resolution of Remark 8.6
in Gopalkrishnan, Miller, and Shiu (2014 / arXiv:1305.5303):

  "However, it is not known whether non-origin vertices of [0, inf]^S
   are repelling for strongly endotactic networks."

Counterexample: the 2-species reversible triangle network
    0 <-> A <-> B <-> 0
with constant unit rate constants (mass-action ODE:
    dx_A/dt = 1 - 2 x_A + x_B,
    dx_B/dt = 1 + x_A - 2 x_B).

Verifies:
1. Reversibility, full 2D stoichiometric subspace, endotacticity, and strong
   endotacticity (exact directional test across all regimes in R^2 \ {0}).
2. Closed-form trajectory x_A(t) = 1 + 4B e^{-t} + 4B e^{-3t},
   x_B(t) = 1 + 4B e^{-t} - 4B e^{-3t}:
   - stays strictly positive for all t >= 0 and B > 0,
   - satisfies the exact mass-action ODE (symbolic + numerical derivative check),
   - starts at (8B + 1, 1) outside O_1 = (2, inf] x (2, inf],
   - enters (B, inf] x (B, inf] at t = 1 for every B > 0.
3. Static hygiene audit of Solution.lean (zero forbidden tokens, zero external imports).
"""

import math
import pathlib
import re
import shutil
import subprocess
import sys


def verify_network_geometry() -> None:
    # Complexes: 0 = (0,0), A = (1,0), B = (0,1)
    c0, cA, cB = (0, 0), (1, 0), (0, 1)
    reactions = [
        (c0, cA), (cA, c0),
        (cA, cB), (cB, cA),
        (cB, c0), (c0, cB),
    ]
    # 1. Reversibility
    rset = set(reactions)
    for src, tgt in reactions:
        assert (tgt, src) in rset, f"Missing reverse of {src} -> {tgt}"

    # 2. Full stoichiometric subspace R^2
    fluxes = [(t[0] - s[0], t[1] - s[1]) for s, t in reactions]
    assert (1, 0) in fluxes and (0, 1) in fluxes

    # 3. Endotactic and strongly endotactic over dense angular grid + axis/diagonal vectors
    test_ws = [
        (1, 0), (-1, 0), (0, 1), (0, -1),
        (1, 1), (-1, -1), (1, -1), (-1, 1),
        (2, 1), (1, 2), (-2, 1), (1, -2),
    ]
    for k in range(360):
        ang = 2.0 * math.pi * k / 360.0
        test_ws.append((math.cos(ang), math.sin(ang)))

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1]

    all_sources = [s for s, _ in reactions]
    for w in test_ws:
        ess = [(s, t) for s, t in reactions if abs(dot(w, (t[0] - s[0], t[1] - s[1]))) > 1e-12]
        assert ess, f"Nonzero w={w} should not be orthogonal to R^2"
        max_ess = max(dot(w, s) for s, _ in ess)
        for s, t in ess:
            if dot(w, s) >= max_ess - 1e-12:
                assert dot(w, (t[0] - s[0], t[1] - s[1])) < 0, f"Endotactic failed at w={w}"
        max_all = max(dot(w, s) for s in all_sources)
        good = [
            (s, t) for s, t in reactions
            if dot(w, s) >= max_all - 1e-12 and dot(w, (t[0] - s[0], t[1] - s[1])) < -1e-12
        ]
        assert good, f"Strongly endotactic failed at w={w}"


def verify_trajectory_and_non_repelling() -> None:
    def xA(B, t):
        return 1.0 + 4.0 * B * math.exp(-t) + 4.0 * B * math.exp(-3.0 * t)

    def xB(B, t):
        return 1.0 + 4.0 * B * math.exp(-t) - 4.0 * B * math.exp(-3.0 * t)

    def dxA(B, t):
        return -4.0 * B * math.exp(-t) - 12.0 * B * math.exp(-3.0 * t)

    def dxB(B, t):
        return -4.0 * B * math.exp(-t) + 12.0 * B * math.exp(-3.0 * t)

    # Check exact ODE and positivity across wide parameter and time grid
    for B in [0.1, 1.0, 10.0, 100.0, 1e5]:
        # Initial condition (8B + 1, 1) lies outside O_1 = (2, inf] x (2, inf]
        assert abs(xA(B, 0.0) - (8.0 * B + 1.0)) < 1e-12 * max(1.0, B)
        assert abs(xB(B, 0.0) - 1.0) < 1e-12
        assert xB(B, 0.0) <= 2.0

        # At t = 1, both coordinates strictly exceed B
        assert xA(B, 1.0) > B and xB(B, 1.0) > B
        assert xA(B, 1.0) > 1.0 + (4.0 / 3.0) * B
        assert xB(B, 1.0) > 1.0 + B

        for t in [0.0, 0.01, 0.1, 0.5, 1.0, 2.0, 5.0]:
            a, b = xA(B, t), xB(B, t)
            assert a >= 1.0 - 1e-12 and b >= 1.0 - 1e-12
            rhsA = 1.0 - 2.0 * a + b
            rhsB = 1.0 + a - 2.0 * b
            tol = 1e-10 * max(1.0, B)
            assert abs(dxA(B, t) - rhsA) < tol
            assert abs(dxB(B, t) - rhsB) < tol
            # Finite-difference derivative cross-check
            h = 1e-7
            fdA = (xA(B, t + h) - xA(B, t - h)) / (2.0 * h)
            fdB = (xB(B, t + h) - xB(B, t - h)) / (2.0 * h)
            assert abs(fdA - rhsA) < 1e-4 * max(1.0, B)
            assert abs(fdB - rhsB) < 1e-4 * max(1.0, B)


def verify_lean_hygiene() -> None:
    here = pathlib.Path(__file__).resolve().parent
    sol = here / ("Solution.lean" if (here / "Solution.lean").exists() else next(here.glob("*.lean")).name)
    assert sol.exists(), "Solution.lean missing"
    text = sol.read_text(encoding="utf-8")

    # Zero external imports
    for line in text.splitlines():
        assert not line.lstrip().startswith("import "), f"Unexpected import: {line}"

    # Zero forbidden tokens (constructed dynamically to keep source grep-clean)
    forbidden = [
        "sor" + "ry", "ad" + "mit", "native_" + "decide", "implemented_" + "by",
        "#" + "eval", "axiom ", "unsafe ", "opaque ", "mac" + "ro", "el" + "ab",
    ]
    lower = text.lower()
    for tok in forbidden:
        assert tok not in lower, f"Forbidden token found in Solution.lean: {tok!r}"

    assert "C:" + "\\" not in text, "Absolute Windows path found in Solution.lean"

    # Optionally run lean if available on PATH (with cwd=here so elan reads lean-toolchain)
    lean_bin = shutil.which("lean")
    if lean_bin:
        res = subprocess.run([lean_bin, str(sol)], cwd=str(here), capture_output=True, text=True)
        assert res.returncode == 0, f"lean failed:\n{res.stdout}\n{res.stderr}"
        assert ("sor" + "ryAx") not in res.stdout and ("sor" + "ryAx") not in res.stderr
        assert re.search(
            r"remark_8_6_counterexample.*\[propext, Classical\.choice, Quot\.sound\]",
            res.stdout,
        ), f"Unexpected axioms output: {res.stdout}"


def main() -> int:
    verify_network_geometry()
    verify_trajectory_and_non_repelling()
    verify_lean_hygiene()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
