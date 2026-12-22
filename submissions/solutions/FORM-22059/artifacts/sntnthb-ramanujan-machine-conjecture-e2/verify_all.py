from fractions import Fraction
import math

def a(n): return (n + 1) * (n + 3)
def b(n): return (n + 3) * n * n

# 1. Exact continued fraction cfFrom
def cfFrom(k, x):
    if k == 0:
        return x
    return cfFrom(k - 1, Fraction(a(k - 1)) + Fraction(b(k)) / x)

def evalCF(n):
    return cfFrom(n, Fraction(a(n)))

# 2. Convergent recurrence p, q (shifted index: p_idx(0)=p_{-1}=1, p_idx(1)=p_0=3, p_idx(n+1)=p_n)
def pq(n):
    # returns (p_{n-1}, p_n, q_{n-1}, q_n) for n >= 0
    pm1, p0 = 1, 3
    qm1, q0 = 0, 1
    for k in range(1, n + 1):
        pm1, p0 = p0, a(k) * p0 + b(k) * pm1
        qm1, q0 = q0, a(k) * q0 + b(k) * qm1
    return pm1, p0, qm1, q0

# 3. Reduced recurrence u, v
def uv(n):
    um1, u0 = 1, 2
    vm1, v0 = 0, 1
    for k in range(1, n + 1):
        um1, u0 = u0, (k + 2) * u0 + k * um1
        vm1, v0 = v0, (k + 2) * v0 + k * vm1
    return um1, u0, vm1, v0

for n in range(0, 12):
    _, pn, _, qn = pq(n)
    _, un, _, vn = uv(n)
    assert evalCF(n) == Fraction(pn, qn)
    f = math.factorial(n + 1) * (n + 3)
    assert 2 * pn == f * un
    assert 3 * qn == f * vn
    assert vn >= math.factorial(n)

print("Checks 1, 2, 3 (evalCF == p/q, reduction to u/v, v_n >= n!) PASSED!")

# 4. Check finite-K identities and bounds
def E(K):
    return sum(Fraction(1, math.factorial(k)) for k in range(K + 1))

def t(k, m):
    return Fraction(2, math.factorial(k) * (k + m + 1) * (k + m + 2) * (k + m + 3))

def g(k, m):
    return Fraction(6, math.factorial(k) * (k + m + 1) * (k + m + 2) * (k + m + 3) * (k + m + 4))

def T(K, m):
    return sum(t(k, m) for k in range(K + 1))

for K in range(0, 8):
    assert T(K, 0) == 2 * E(K + 3) - 5
    assert -T(K, 1) == (2 * E(K + 3) - 5) * 2 - 1 + Fraction(6, math.factorial(K + 4))
    for m in range(1, 6):
        assert m * T(K, m - 1) - (m + 2) * T(K, m) - T(K, m + 1) == g(K, m)
    if K >= 4:
        assert Fraction(8, 3) < E(K) < Fraction(3, 1)

print("Check 4 (T(K,0), T(K,1), telescoping, 8/3 < E(K) < 3) PASSED!")

# 5. Check effective error bound |evalCF(n) - 3/(-10+4e)| <= 27 / ((n+1)^3 * n!)
e_hi = E(30) + Fraction(1, math.factorial(30))
e_lo = E(30)
for n in range(0, 12):
    cf = evalCF(n)
    err_hi = max(abs(cf - Fraction(3) / (-10 + 4 * e_lo)), abs(cf - Fraction(3) / (-10 + 4 * e_hi)))
    bnd = Fraction(27, (n + 1)**3 * math.factorial(n))
    assert err_hi <= bnd, f"Failed at n={n}: {float(err_hi)} > {float(bnd)}"
    print(f"n={n:2d}: |evalCF(n) - 3/(-10+4e)| <= {float(err_hi):.3e} <= {float(bnd):.3e}")

print("ALL CHECKS PASSED!")
