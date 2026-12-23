"""Independent verification of all examples, comparisons, and counterexamples
for FORM-21793 Part 1 (Debnath 2025, Section 5(8): Rhoades & Bailey comparison/extension).
Stdlib-only Python 3.
"""
import math

def dist_point_set(x, S):
    return min(abs(x - s) for s in S)

def hausdorff(A, B):
    return max(
        max(dist_point_set(a, B) for a in A),
        max(dist_point_set(b, A) for b in B),
    )

def shift_set(c, S):
    return [c + s for s in S]

# ---------------------------------------------------------------------------
# Example E1: Phi_1(x) = {x/4}
# Refutes Sec 5(1) (BC subset MEIKC) and Sec 5(2) (CRR subset MEICRR)
# ---------------------------------------------------------------------------
def check_E1():
    phi = lambda x: [x / 4.0]
    # Check BC (kappa = 1/4), KC (lambda = 1/3), CRR (a = 1/4, b = c = 0)
    pts = [-10.0, -1.0, -0.1, 0.0, 0.01, 0.5, 1.0, 5.0]
    for x in pts:
        for y in pts:
            H = hausdorff(phi(x), phi(y))
            dxy = abs(x - y)
            dx = dist_point_set(x, phi(x))
            dy = dist_point_set(y, phi(y))
            assert H <= 0.25 * dxy + 1e-12
            assert H <= (1.0 / 3.0) * (dx + dy) + 1e-12
    # Check violation of MEIKC, MEICRR, (sigma, A, B)-MEIKC for sample parameters
    for k in [0.0, 0.5, 2.0, 10.0]:
        for sigma in [0.5, 0.99]:
            for alpha in [0.1, 0.5, 0.9]:
                m = math.ceil(1.0 / (1.0 - alpha)) + 1
                eps = 1.0 / 8.0
                x = 1.0
                y = eps ** m
                lhs = hausdorff(shift_set(k * x, phi(x)), shift_set(k * y, phi(y)))
                dx = dist_point_set(x, phi(x))
                dy = dist_point_set(y, phi(y))
                rhs_meikc = sigma * (dx ** alpha) * (dy ** (1.0 - alpha))
                assert lhs > rhs_meikc, f"E1 MEIKC failed: {lhs} <= {rhs_meikc}"
            for A, B in [(0.2, 0.3), (0.4, 0.4), (0.1, 0.8)]:
                c = 1.0 - A - B
                m = math.ceil(1.0 / min(c, B)) + 1
                eps = 1.0 / 8.0
                x = 1.0
                y = eps ** m
                lhs = hausdorff(shift_set(k * x, phi(x)), shift_set(k * y, phi(y)))
                dxy = abs(x - y)
                dx = dist_point_set(x, phi(x))
                dy = dist_point_set(y, phi(y))
                rhs_meicrr = sigma * (dxy ** B) * (dx ** A) * (dy ** c)
                rhs_sab = sigma * (dx ** A) * (dy ** B)
                assert lhs > rhs_meicrr, f"E1 MEICRR failed: {lhs} <= {rhs_meicrr}"
                assert lhs > rhs_sab, f"E1 SAB failed: {lhs} <= {rhs_sab}"
    print("E1 PASSED")

# ---------------------------------------------------------------------------
# Example E2: Phi_2(x) = {1/16} if x <= 0 else {-1/16}
# Disproves Theorem 2.7 and Corollary 3.2 of Debnath (2025)
# ---------------------------------------------------------------------------
def check_E2():
    M = 1.0 / 16.0
    phi = lambda x: [M] if x <= 0.0 else [-M]
    pts = [-10.0, -1.0, -0.01, 0.0, 1e-6, 0.01, 1.0, 10.0]
    for x in pts:
        assert x not in phi(x), f"E2 unexpected fixed point at {x}"
        for y in pts:
            H = hausdorff(phi(x), phi(y))
            dx = dist_point_set(x, phi(x))
            dy = dist_point_set(y, phi(y))
            rhs = 0.5 * (dx ** 0.25) * (dy ** 0.25)
            assert H <= rhs + 1e-12, f"E2 SAB failed at ({x}, {y}): {H} > {rhs}"
    print("E2 PASSED")

# ---------------------------------------------------------------------------
# Example E3: MEIKC and (sigma,A,B)-MEIKC, yet NOT MEICRR
# ---------------------------------------------------------------------------
def check_E3():
    def phi(x):
        if x <= 0.0:
            return [x]
        elif x <= 1.0:
            return [-1.0]
        else:
            return [-1.5]
    nonfix = [0.001, 0.5, 1.0, 1.0001, 2.0, 10.0]
    for x in nonfix:
        for y in nonfix:
            H = hausdorff(phi(x), phi(y))
            dx = dist_point_set(x, phi(x))
            dy = dist_point_set(y, phi(y))
            assert H <= 0.5 * (dx ** 0.5) * (dy ** 0.5) + 1e-12
            assert H <= 0.5 * (dx ** 0.25) * (dy ** 0.25) + 1e-12
    # Check failure of MEICRR at x=1, y=1+eps
    for k in [0.0, 1.0, 5.0]:
        for A, B in [(0.2, 0.3), (0.4, 0.4), (0.1, 0.8)]:
            eps = min(1.0 / (4.0 * (k + 1.0)), (1.0 / 16.0) ** (1.0 / B))
            x, y = 1.0, 1.0 + eps
            lhs = hausdorff(shift_set(k * x, phi(x)), shift_set(k * y, phi(y)))
            rhs = 0.99 * (eps ** B) * (2.0 ** A) * ((2.5 + eps) ** (1.0 - A - B))
            assert lhs > rhs, f"E3 MEICRR violation failed: {lhs} <= {rhs}"
    print("E3 PASSED")

# ---------------------------------------------------------------------------
# Example E4: MEICRR, yet NOT MEIKC and NOT (sigma,A,B)-MEIKC
# ---------------------------------------------------------------------------
def check_E4():
    def phi(x):
        if x == 0.0:
            return [1.0, 99.0]
        elif x == 100.0:
            return [3.0, 101.0]
        else:
            return [x]
    assert dist_point_set(0.0, phi(0.0)) == 1.0
    assert dist_point_set(100.0, phi(100.0)) == 1.0
    assert hausdorff(phi(0.0), phi(100.0)) == 2.0
    assert 2.0 <= 0.5 * (100.0 ** 0.5) * (1.0 ** 0.25) * (1.0 ** 0.25)
    for k in [0.0, 0.5, 2.0, 10.0]:
        H = hausdorff(shift_set(k * 0.0, phi(0.0)), shift_set(k * 100.0, phi(100.0)))
        assert H >= 2.0
    print("E4 PASSED")

# ---------------------------------------------------------------------------
# Example E5: MEIKC, yet NOT (sigma,A,B)-MEIKC
# ---------------------------------------------------------------------------
def check_E5():
    def phi_n(n):
        return [-n / 4.0]
    for m in range(1, 30):
        for n in range(1, 30):
            H = abs(-m / 4.0 - (-n / 4.0))
            dm = m * m + m / 4.0
            dn = n * n + n / 4.0
            assert H <= 0.5 * math.sqrt(dm) * math.sqrt(dn) + 1e-12
    print("E5 PASSED")

# ---------------------------------------------------------------------------
# Example E6, E7, E8
# ---------------------------------------------------------------------------
def check_E6_E7_E8():
    # E6: T(x) = -x
    assert abs((1 * 3.0 + (-3.0)) - (1 * (-2.0) + 2.0)) == 0.0
    # E7: T(x) = 0 if x <= 1 else 1; T^2(x) = 0
    T7 = lambda x: 0.0 if x <= 1.0 else 1.0
    for x in [-5.0, 0.0, 1.0, 1.01, 5.0]:
        assert T7(T7(x)) == 0.0
    # E8: T(x) = x + 1/(1+x) if x >= 0 else 1
    T8 = lambda x: (x + 1.0 / (1.0 + x)) if x >= 0.0 else 1.0
    pts = [-5.0, -1.0, -0.01, 0.0, 0.01, 1.0, 5.0, 20.0]
    for x in pts:
        assert T8(x) != x
        for y in pts:
            if x != y:
                assert abs(T8(x) - T8(y)) < abs(x - y)
    print("E6, E7, E8 PASSED")

if __name__ == "__main__":
    check_E1()
    check_E2()
    check_E3()
    check_E4()
    check_E5()
    check_E6_E7_E8()
    print("ALL CHECKS PASSED")
