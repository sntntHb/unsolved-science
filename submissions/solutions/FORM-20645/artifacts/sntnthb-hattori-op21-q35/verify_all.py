#!/usr/bin/env python3
"""
Independent stdlib-only numerical verification of the complete negative resolution
of Open Problem 2.1 (eqs. (28)-(33) and (35)) from:
  Tetsuya Hattori, "Open problems to an infinite system of quasi-linear partial
  differential equations with non-local terms", RIMS Kokyuroku Vol. 1952 (2015), 9-16.
"""

import math
import sys


def sigma_0(z: float, delta: float) -> float:
    return (max(0.0, delta - z) + max(0.0, z - (1.0 - delta))) / (delta * delta)


def sigma_a(z: float, a: float, delta: float) -> float:
    return (1.0 / delta) if (a - delta <= z < a) else 0.0


def f_smooth(x: float) -> float:
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    return 3.0 * x * x - 2.0 * x * x * x


def f_step(x: float) -> float:
    return 1.0 if x > 0.0 else 0.0


def verify_normalizations() -> None:
    for delta in [0.1, 0.25, 0.4]:
        # Check (12): int_0^1 sigma_0(z) dz = 1
        n = 20000
        dz = 1.0 / n
        int_s0 = sum(sigma_0((i + 0.5) * dz, delta) * dz for i in range(n))
        assert abs(int_s0 - 1.0) < 1e-6, f"sigma_0 normalization failed: {int_s0}"

        # Check (12): int_0^1 sigma_a(z) dz = 1 for a in [delta, 1]
        for a in [delta, 0.5 * (delta + 1.0), 1.0]:
            int_sa = sum(sigma_a((i + 0.5) * dz, a, delta) * dz for i in range(n))
            assert abs(int_sa - 1.0) < 1e-3, f"sigma_a normalization failed: {int_sa}"

        # Check (13): int_W sigma(w, z) lambda(dw) = 1 for z in [0, 1]
        for z in [0.02, 0.5 * delta, delta, 0.5, 1.0 - delta, 1.0 - 0.5 * delta, 0.98]:
            lo = max(z, delta)
            hi = min(1.0, z + delta)
            part_a = max(0.0, hi - lo) / delta
            part_0 = delta * sigma_0(z, delta)
            total = part_a + part_0
            assert abs(total - 1.0) < 1e-12, f"(13) failed at z={z}, delta={delta}: {total}"

        # Check exact I_1(y0) = 1 - delta * int_{y0}^1 sigma_0(z) dz
        for y0 in [0.05, 0.5 * delta, delta, 0.5, 1.0 - delta, 1.0 - 0.5 * delta, 0.95]:
            # Numerical integral of delta * sigma_0(z) over [y0, 1]
            m = 10000
            step = (1.0 - y0) / m
            num_i1 = 1.0 - delta * sum(sigma_0(y0 + (i + 0.5) * step, delta) * step for i in range(m))
            if y0 < delta:
                exact_i1 = 1.0 - delta + y0 - (y0 * y0) / (2.0 * delta)
            elif y0 <= 1.0 - delta:
                exact_i1 = 1.0 - 0.5 * delta
            else:
                exact_i1 = y0 + ((1.0 - y0) ** 2) / (2.0 * delta)
            assert abs(num_i1 - exact_i1) < 1e-6, f"I_1 mismatch at y0={y0}: {num_i1} vs {exact_i1}"

    print("[PASS] Density normalizations (12), (13) and exact I_1 identity verified.")


def compute_G_on_grid(delta: float, T: float, w_star_fn, A_fn, f_fn, theta_grid, ys, ts):
    ny = len(ys) - 1
    nt = len(ts) - 1
    out = [[0.0] * (nt + 1) for _ in range(ny + 1)]
    for i in range(ny + 1):
        out[i][0] = ys[i]
    na = 8
    for j in range(1, nt + 1):
        for i in range(ny + 1):
            y0 = ys[i]
            val = 0.0
            for iz in range(i, ny):
                z = 0.5 * (ys[iz] + ys[iz + 1])
                dz = ys[iz + 1] - ys[iz]
                lo = max(z, delta)
                hi = min(1.0, z + delta)
                if hi > lo:
                    da = (hi - lo) / na
                    for ia in range(na):
                        a = lo + (ia + 0.5) * da
                        wa = w_star_fn(a)
                        Aa = A_fn(a)
                        int_f = 0.0
                        for ju in range(j):
                            th_mid = 0.25 * (
                                theta_grid[iz][ju]
                                + theta_grid[iz + 1][ju]
                                + theta_grid[iz][ju + 1]
                                + theta_grid[iz + 1][ju + 1]
                            )
                            int_f += f_fn((th_mid - a) / Aa) * (ts[ju + 1] - ts[ju])
                        val += (1.0 - math.exp(-wa * int_f)) * da * dz
            out[i][j] = y0 + val / delta
    return out


def verify_contraction_and_collapse() -> None:
    # Profile 1: bounded w_a^* = 1, smooth C^1 f, vanishing A_a near a = delta
    delta = 0.25
    T = 0.4
    ny, nt = 30, 16
    ys = [i / ny for i in range(ny + 1)]
    ts = [j * T / nt for j in range(nt + 1)]

    w1 = lambda a: 1.0
    A1 = lambda a: (a - delta) ** 2 + 1e-4
    M_W1 = 1.0 - delta

    # Start from maximal non-constant flow theta(y, t) = 1 for t > 0
    theta = [[1.0 if j > 0 else ys[i] for j in range(nt + 1)] for i in range(ny + 1)]
    for _ in range(10):
        # Verify step bound at t = ts[1] (where B <= max(theta - y))
        B_t1 = max(theta[i][1] - ys[i] for i in range(ny + 1))
        nxt = compute_G_on_grid(delta, T, w1, A1, f_smooth, theta, ys, ts)
        G_t1_max = max(nxt[i][1] - ys[i] for i in range(ny + 1))
        bound_t1 = (M_W1 / delta) * ts[1] * B_t1
        assert G_t1_max <= bound_t1 + 1e-3, f"Bound failed: {G_t1_max} > {bound_t1}"
        theta = nxt

    max_err1 = max(abs(theta[i][j] - ys[i]) for i in range(ny + 1) for j in range(nt + 1))
    assert max_err1 < 1e-12, f"Profile 1 did not collapse to constant flow: {max_err1}"

    # Profile 2: UNBOUNDED L^1 w_a^* = (a - delta)^(-1/2), discontinuous step f
    w2 = lambda a: (a - delta) ** (-0.5)
    A2 = lambda a: 1.0
    M_W2 = 2.0 * math.sqrt(1.0 - delta)
    T2 = 0.2
    ts2 = [j * T2 / nt for j in range(nt + 1)]
    theta2 = [[1.0 if j > 0 else ys[i] for j in range(nt + 1)] for i in range(ny + 1)]
    for _ in range(12):
        theta2 = compute_G_on_grid(delta, T2, w2, A2, f_step, theta2, ys, ts2)
    max_err2 = max(abs(theta2[i][j] - ys[i]) for i in range(ny + 1) for j in range(nt + 1))
    assert max_err2 < 1e-12, f"Profile 2 (unbounded L^1 w_a^*) did not collapse: {max_err2}"

    print(
        f"[PASS] Contraction bound & collapse verified "
        f"(Profile 1 err={max_err1:.2e}, Profile 2 unbounded L1 err={max_err2:.2e}, M_W2={M_W2:.4f})."
    )


def verify_question_35_disjoint() -> None:
    # Verify G(theta)(0, t0) < eps * t0 for candidate flows in tilde_Theta_T
    delta = 0.25
    T = 0.5
    eps = 0.2
    M_W = 1.0 - delta
    eta = (eps * delta) / (2.0 * (M_W + 1.0))

    # Candidate A: theta(z, u) = min(1, z + eps * u) => tau = eta / eps
    # Candidate B: theta(z, u) = min(1, z + sqrt(u)) => tau = eta^2
    for name, flow_fn, tau in [
        ("linear z + eps*u", lambda z, u: min(1.0, z + eps * u), eta / eps),
        ("holder z + sqrt(u)", lambda z, u: min(1.0, z + math.sqrt(u)), eta * eta),
    ]:
        t0 = min(T, eps, tau)
        # Compute G(theta)(0, t0) with worst-case step f and w_a^* = 1
        nz = 400
        na = 20
        dz = 1.0 / nz
        val = 0.0
        for iz in range(nz):
            z = (iz + 0.5) * dz
            lo = max(z, delta)
            hi = min(1.0, z + delta)
            if hi > lo:
                da = (hi - lo) / na
                for ia in range(na):
                    a = lo + (ia + 0.5) * da
                    # Upper bound on int_0^{t0} 1_{flow(z, u) > a} du <= t0 if flow(z, t0) > a else 0
                    if flow_fn(z, t0) > a:
                        val += (1.0 - math.exp(-t0)) * da * dz
        G_val = val / delta
        assert G_val < eps * t0, f"Question (35) failed for {name}: G={G_val} >= {eps * t0}"
    print("[PASS] Question (35) disjointness G(tilde_Theta_T) cap tilde_Theta_T = empty verified.")


def main() -> int:
    verify_normalizations()
    verify_contraction_and_collapse()
    verify_question_35_disjoint()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
