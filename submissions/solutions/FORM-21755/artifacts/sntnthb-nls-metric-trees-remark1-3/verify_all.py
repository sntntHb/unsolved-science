#!/usr/bin/env python3
"""
Independent stdlib-only verification of the resolution of Remark 1.3 (Parts 1 & 2)
in Dovetta, Serra, and Tilli, "NLS ground states on metric trees: existence results
and open questions" (JLMS 2020, arXiv:1905.00655).

Verifies:
  1. Exact generalized eigenfunction psi(s) and bottom of spectrum lambda1 = arcsin(1/3)^2.
  2. Sharpness of lambda1 via radial tent test functions on T_o and T.
  3. New Poincare-Sobolev inequality with L^q remainder on T and T_o (including u(o) != 0).
  4. Remark 1.3 Part 1 (p in (2, 4)): explicit positive lower bounds mu0(p, T) and mu0(p, T_o).
  5. Remark 1.3 Part 2 (p = 4 and p in (2, 6)): explicit L^p and L^inf non-vanishing lower bounds.
"""

import math
import random

SQRT2 = math.sqrt(2.0)
OMEGA = math.asin(1.0 / 3.0)
LAMBDA1 = OMEGA * OMEGA


def psi(s: float) -> float:
    return SQRT2 * math.cos(OMEGA * s) - math.sin(OMEGA * s)


def psi_prime(s: float) -> float:
    return -OMEGA * (SQRT2 * math.sin(OMEGA * s) + math.cos(OMEGA * s))


def psi_double_prime(s: float) -> float:
    return -LAMBDA1 * psi(s)


def alpha_q(q: float) -> float:
    return 2.0 ** (-(0.5 - 1.0 / q))


def K_T(q: float) -> float:
    a = alpha_q(q)
    return 2.0 / ((1.0 - a) ** 2)


def K_To(q: float) -> float:
    return (3.0 ** (1.0 - 2.0 / q)) * K_T(q)


def mu0_T(p: float) -> float:
    q = 4.0 / (4.0 - p)
    return (p / (2.0 * K_T(q))) ** (2.0 / (p - 2.0))


def mu0_To(p: float) -> float:
    q = 4.0 / (4.0 - p)
    return (p / (2.0 * K_To(q))) ** (2.0 / (p - 2.0))


def simpson01(f, n: int = 200) -> float:
    """Composite Simpson's rule on [0, 1] with even n."""
    h = 1.0 / n
    total = f(0.0) + f(1.0)
    for k in range(1, n):
        total += (4.0 if k % 2 == 1 else 2.0) * f(k * h)
    return total * h / 3.0


def check_eigenfunction():
    assert abs(math.sin(OMEGA) - 1.0 / 3.0) < 1e-15
    assert abs(math.cos(OMEGA) - 2.0 * SQRT2 / 3.0) < 1e-15
    assert abs(psi(0.0) - SQRT2) < 1e-15
    assert abs(psi(1.0) - 1.0) < 1e-15
    assert abs(psi_prime(0.0) - (-OMEGA)) < 1e-15
    assert abs(psi_prime(1.0) - (-SQRT2 * OMEGA)) < 1e-15

    # Exact Kirchhoff boundary cancellation at every interior vertex:
    # parent outgoing term + 2 * child incoming term = 0
    parent_coeff = psi(1.0) * psi_prime(1.0) / (psi(1.0) ** 2)
    child_coeff = -psi(0.0) * psi_prime(0.0) / (psi(0.0) ** 2)
    assert abs(parent_coeff + 2.0 * child_coeff) < 1e-15

    # Global bounds 1 <= psi(s) <= sqrt(2) and ODE check on [0, 1]
    for i in range(1001):
        s = i / 1000.0
        val = psi(s)
        assert 1.0 - 1e-14 <= val <= SQRT2 + 1e-14
        # Finite difference check of -psi'' = lambda1 * psi
        if 0 < i < 1000:
            h = 1e-4
            fd = (psi(s + h) - 2.0 * val + psi(s - h)) / (h * h)
            assert abs(fd - psi_double_prime(s)) < 1e-6


def check_lambda1_sharp():
    prev_excess = float("inf")
    for m in (2, 4, 8, 16, 32):
        N = 2 * m
        kin = 0.0
        l2 = 0.0
        for k in range(2 * N):
            # 2^k identical edges at level k; factor 2^k cancels with (2^{-k/2})^2 = 2^{-k}
            if k < N:
                tent = lambda s, kk=k: kk + s
                dtent = lambda s: 1.0
            else:
                tent = lambda s, kk=k, NN=N: 2 * NN - (kk + s)
                dtent = lambda s: -1.0
            u = lambda s, t=tent: psi(s) * t(s)
            du = lambda s, t=tent, dt=dtent: psi_prime(s) * t(s) + psi(s) * dt(s)
            kin += simpson01(lambda s, d=du: d(s) * d(s), n=60)
            l2 += simpson01(lambda s, f=u: f(s) * f(s), n=60)
        rayleigh = kin / l2
        excess = rayleigh - LAMBDA1
        assert excess > 0.0
        assert excess < 8.0 / (m * m) + 1e-10
        assert excess < prev_excess
        prev_excess = excess


def build_random_rooted_tree(D: int, rng: random.Random, zero_root: bool):
    """
    Build a piecewise-linear C1-smoothed (cubic Hermite) function on T_o up to depth D.
    Represented by vertex values v[e] for |e| <= D (with v[e] = 0 for |e| = D+1, and
    v_root = 0 if zero_root else random).
    """
    # Enumerate edges as tuples of bools of length 0..D
    edges = [()]
    for k in range(D):
        for e in list(edges):
            if len(e) == k:
                edges.append((False,) + e)
                edges.append((True,) + e)

    v_end = {}
    for e in edges:
        if len(e) == D:
            v_end[e] = 0.0
        else:
            v_end[e] = rng.uniform(-1.0, 1.0)
    v_root = 0.0 if zero_root else rng.uniform(-1.0, 1.0)

    def edge_fns(e):
        a = v_root if len(e) == 0 else v_end[e[1:]]
        b = v_end[e]
        # Cubic Hermite interpolation with zero endpoint derivatives (exact C^1 at vertices!)
        u = lambda s, a=a, b=b: a + (b - a) * (3.0 * s * s - 2.0 * s * s * s)
        du = lambda s, a=a, b=b: (b - a) * (6.0 * s - 6.0 * s * s)
        return u, du

    return edges, edge_fns


def check_poincare_sobolev_and_remark1_3():
    rng = random.Random(20261222)
    q_list = [2.5, 3.0, 4.0, 5.0, 8.0, 12.0]

    # 1. Test Poincare-Sobolev on T_o (both u(o) = 0 and u(o) != 0) and on T
    for trial in range(12):
        D = 4
        # Rooted tree with u(o) = 0
        edges, edge_fns = build_random_rooted_tree(D, rng, zero_root=True)
        kin = sum(simpson01(lambda s, du=edge_fns(e)[1]: du(s) ** 2, 40) for e in edges)
        l2 = sum(simpson01(lambda s, u=edge_fns(e)[0]: u(s) ** 2, 40) for e in edges)
        rem = kin - LAMBDA1 * l2
        assert rem > 0.0
        for q in q_list:
            lp_q = sum(simpson01(lambda s, u=edge_fns(e)[0], qq=q: abs(u(s)) ** qq, 40) for e in edges)
            assert lp_q ** (2.0 / q) <= K_T(q) * rem + 1e-12

        # Rooted tree WITHOUT u(o) = 0
        edges2, edge_fns2 = build_random_rooted_tree(D, rng, zero_root=False)
        kin2 = sum(simpson01(lambda s, du=edge_fns2(e)[1]: du(s) ** 2, 40) for e in edges2)
        l2_2 = sum(simpson01(lambda s, u=edge_fns2(e)[0]: u(s) ** 2, 40) for e in edges2)
        rem2 = kin2 - LAMBDA1 * l2_2
        assert rem2 > 0.0
        for q in q_list:
            lp_q2 = sum(simpson01(lambda s, u=edge_fns2(e)[0], qq=q: abs(u(s)) ** qq, 40) for e in edges2)
            assert lp_q2 ** (2.0 / q) <= K_To(q) * rem2 + 1e-12

        # Unrooted tree T (3 distinct branches matching at root)
        root_val = rng.uniform(-1.0, 1.0)
        tot_kin = 0.0
        tot_l2 = 0.0
        tot_lp = {q: 0.0 for q in q_list}
        for _ in range(3):
            es, _ = build_random_rooted_tree(D, rng, zero_root=False)
            v_end = {e: (0.0 if len(e) == D else rng.uniform(-1.0, 1.0)) for e in es}
            for e in es:
                a = root_val if len(e) == 0 else v_end[e[1:]]
                b = v_end[e]
                u = lambda s, a=a, b=b: a + (b - a) * (3.0 * s * s - 2.0 * s * s * s)
                du = lambda s, a=a, b=b: (b - a) * (6.0 * s - 6.0 * s * s)
                tot_kin += simpson01(lambda s, d=du: d(s) ** 2, 40)
                tot_l2 += simpson01(lambda s, f=u: f(s) ** 2, 40)
                for q in q_list:
                    tot_lp[q] += simpson01(lambda s, f=u, qq=q: abs(f(s)) ** qq, 40)
        tot_rem = tot_kin - LAMBDA1 * tot_l2
        assert tot_rem > 0.0
        for q in q_list:
            assert tot_lp[q] ** (2.0 / q) <= K_T(q) * tot_rem + 1e-12

    # 2. Verify Remark 1.3 Part 1 (p in (2, 4)): explicit mu0 > 0 and strict energy lower bound
    for p in (2.2, 2.5, 3.0, 3.5, 3.8):
        mT = mu0_T(p)
        mTo = mu0_To(p)
        assert mT > 0.0
        assert mTo > 0.0
        assert mTo < mT

        # Rescale a random function on T_o to mass mu = 0.5 * mTo and verify E(u) > (lambda1/2)*mu
        edges, edge_fns = build_random_rooted_tree(4, rng, zero_root=False)
        kin = sum(simpson01(lambda s, du=edge_fns(e)[1]: du(s) ** 2, 40) for e in edges)
        l2 = sum(simpson01(lambda s, u=edge_fns(e)[0]: u(s) ** 2, 40) for e in edges)
        lp_p = sum(simpson01(lambda s, u=edge_fns(e)[0], pp=p: abs(u(s)) ** pp, 40) for e in edges)
        mu = 0.5 * mTo
        scale = math.sqrt(mu / l2)
        energy = 0.5 * (scale ** 2) * kin - (scale ** p) * lp_p / p
        assert energy > 0.5 * LAMBDA1 * mu

    # 3. Verify Remark 1.3 Part 2 (p = 4 and p in (2, 6)): explicit L^p and L^inf lower bounds
    for p in (2.5, 3.0, 4.0, 5.0, 5.5):
        c_T = (p / (2.0 * K_T(p))) ** (p / (p - 2.0))
        c_To = (p / (2.0 * K_To(p))) ** (p / (p - 2.0))
        assert c_T > 0.0
        assert c_To > 0.0

        # Scale a non-zero function on T_o until E(u) = (lambda1 / 2) * l2 (threshold), check bounds!
        edges, edge_fns = build_random_rooted_tree(4, rng, zero_root=False)
        kin = sum(simpson01(lambda s, du=edge_fns(e)[1]: du(s) ** 2, 40) for e in edges)
        l2 = sum(simpson01(lambda s, u=edge_fns(e)[0]: u(s) ** 2, 40) for e in edges)
        lp_p = sum(simpson01(lambda s, u=edge_fns(e)[0], pp=p: abs(u(s)) ** pp, 40) for e in edges)
        linf = max(max(abs(edge_fns(e)[0](i / 40.0)) for i in range(41)) for e in edges)
        rem = kin - LAMBDA1 * l2
        # Threshold scale: (scale^2 / 2) * rem = (scale^p / p) * lp_p
        scale = ((p * rem) / (2.0 * lp_p)) ** (1.0 / (p - 2.0))
        l2_s = (scale ** 2) * l2
        lp_s = (scale ** p) * lp_p
        linf_s = scale * linf
        assert lp_s >= c_To - 1e-12
        assert (linf_s ** (p - 2.0)) * l2_s >= c_To - 1e-12


def main():
    check_eigenfunction()
    check_lambda1_sharp()
    check_poincare_sobolev_and_remark1_3()
    print(f"omega       = {OMEGA:.12f}")
    print(f"lambda1     = {LAMBDA1:.12f}")
    print(f"K_T(4)      = {K_T(4.0):.12f}")
    print(f"K_To(4)     = {K_To(4.0):.12f}")
    print(f"mu0_T(3)    = {mu0_T(3.0):.12e}")
    print(f"mu0_To(3)   = {mu0_To(3.0):.12e}")
    print(f"(2/K_T(4))^2  = {(2.0 / K_T(4.0)) ** 2:.12e}")
    print(f"(2/K_To(4))^2 = {(2.0 / K_To(4.0)) ** 2:.12e}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
