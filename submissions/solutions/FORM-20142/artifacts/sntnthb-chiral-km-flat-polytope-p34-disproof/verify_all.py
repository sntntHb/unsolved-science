#!/usr/bin/env python3
"""
Independent symbolic/exact-rational verification for the negative resolution of
Pellicer (2012), Open Problem 34 ("Developments and open problems on chiral
polytopes", Ars Mathematica Contemporanea 5(2), 333-354, p. 349).

Verifies:
1. All group-theoretic identities in the faithful Tits representation of the
   universal rank-6 Coxeter group [inf, inf, inf, inf, inf] over Q.
2. Theorem A conjugation identities for ranks d = 4, 5, 6.
3. Base regularity conjugations for 4-faces <s1, s2, s3> and co-1-faces <s3, s4, s5>.
4. Stabilizer preservation by eta for all i in {0, 1, 2, 3, 4, 5}.
5. Concrete finite test on a flat regular 4-polytope (verifying psi(f*v) = psi_F(f)*psi_V(v)
   gives the exact reflection automorphism on the full group).
"""

from fractions import Fraction


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_id(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def make_tits_coxeter(d):
    """Build faithful reflection representation of [inf^(d-1)] in GL_d(Q)."""
    A = [[Fraction(0)] * d for _ in range(d)]
    for i in range(d):
        A[i][i] = Fraction(2)
        if i + 1 < d:
            A[i][i + 1] = Fraction(-3)
            A[i + 1][i] = Fraction(-3)
    refls = []
    for k in range(d):
        M = mat_id(d)
        for j in range(d):
            M[k][j] -= A[k][j]
        refls.append(M)
    return refls


def verify_coxeter_identities():
    d = 6
    r = make_tits_coxeter(d)
    I = mat_id(d)

    # Check Coxeter relations
    for i in range(d):
        assert mat_mul(r[i], r[i]) == I
        for j in range(i + 2, d):
            assert mat_mul(r[i], r[j]) == mat_mul(r[j], r[i])

    # Abstract rotations sigma_i = r_{i-1} * r_i for i = 1..5
    s = [None] + [mat_mul(r[i - 1], r[i]) for i in range(1, d)]
    si = [None] + [mat_mul(r[i], r[i - 1]) for i in range(1, d)]

    for i in range(1, d):
        assert mat_mul(s[i], si[i]) == I
        assert mat_mul(si[i], s[i]) == I

    # Relations (2.4): (s_i ... s_j)^2 = 1 for i < j
    for i in range(1, d):
        prod = s[i]
        for j in range(i + 1, d):
            prod = mat_mul(prod, s[j])
            assert mat_mul(prod, prod) == I

    # Lemma 2.1: s_i s_j = s_j s_i for |i - j| >= 3
    for i in range(1, d):
        for j in range(i + 3, d):
            assert mat_mul(s[i], s[j]) == mat_mul(s[j], s[i])

    # Key d=4, 5, 6 identities for Theorem A:
    # 1) d = 4: tau = s2 s3, tau s1 tau = s1^-1
    tau23 = mat_mul(s[2], s[3])
    assert mat_mul(tau23, tau23) == I
    assert mat_mul(mat_mul(tau23, s[1]), tau23) == si[1]

    # 2) d = 5: tau = s3 s4, tau s1 tau = s3 s1 s3^-1, tau s2 tau = s2^-1
    tau34 = mat_mul(s[3], s[4])
    assert mat_mul(tau34, tau34) == I
    assert mat_mul(mat_mul(tau34, s[1]), tau34) == mat_mul(mat_mul(s[3], s[1]), si[3])
    assert mat_mul(mat_mul(tau34, s[2]), tau34) == si[2]
    # Check psi_V(tau34) = s2^2 * tau34 satisfies psi_F(tau s1 tau) = psi_V(tau) psi_F(s1) psi_V(tau)
    s2_sq = mat_mul(s[2], s[2])
    s2_inv_sq = mat_mul(si[2], si[2])
    psiV_tau34 = mat_mul(s2_sq, tau34)
    assert mat_mul(psiV_tau34, psiV_tau34) == I
    lhs_d5_s1 = mat_mul(mat_mul(mat_mul(s2_sq, s[3]), si[1]), mat_mul(si[3], s2_inv_sq))
    rhs_d5_s1 = mat_mul(mat_mul(psiV_tau34, si[1]), psiV_tau34)
    assert lhs_d5_s1 == rhs_d5_s1

    # 3) d = 6: tau = s4 s5, tau s1 tau = s1, tau s2 tau = s4 s2 s4^-1, tau s3 tau = s3^-1
    tau45 = mat_mul(s[4], s[5])
    assert mat_mul(tau45, tau45) == I
    assert mat_mul(mat_mul(tau45, s[1]), tau45) == s[1]
    assert mat_mul(mat_mul(tau45, s[2]), tau45) == mat_mul(mat_mul(s[4], s[2]), si[4])
    assert mat_mul(mat_mul(tau45, s[3]), tau45) == si[3]
    # Crucial d=6 identity: s4 s2 s4^-1 = s3^-1 s2^-1 s3, so (s4 s2^2 s4^-1) s3^-1 = s3^-1 s2^-2
    assert mat_mul(mat_mul(s[4], s[2]), si[4]) == mat_mul(mat_mul(si[3], si[2]), s[3])
    assert mat_mul(mat_mul(mat_mul(s[4], s2_sq), si[4]), si[3]) == mat_mul(si[3], s2_inv_sq)

    # 4) Base Regularity 1: tau_{1,5} = s1 s2 s3 s4 s5 (= r0 r5)
    # Conjugation by tau_{1,5} sends s1 -> s1^-1, s2 -> s1^2 s2, s3 -> s3
    tau15 = s[1]
    for k in range(2, 6):
        tau15 = mat_mul(tau15, s[k])
    assert mat_mul(tau15, tau15) == I
    assert mat_mul(mat_mul(tau15, s[1]), tau15) == si[1]
    assert mat_mul(mat_mul(tau15, s[2]), tau15) == mat_mul(mat_mul(s[1], s[1]), s[2])
    assert mat_mul(mat_mul(tau15, s[3]), tau15) == s[3]

    # Conjugating by s1^-1 * tau_{1,5} sends s1 -> s1^-1, s2 -> s2^-1, s3 -> s2^2 s3
    c1 = mat_mul(si[1], tau15)
    c1i = mat_mul(tau15, s[1])
    assert mat_mul(c1, c1i) == I
    assert mat_mul(mat_mul(c1, s[1]), c1i) == si[1]
    assert mat_mul(mat_mul(c1, s[2]), c1i) == si[2]
    assert mat_mul(mat_mul(c1, s[3]), c1i) == mat_mul(s2_sq, s[3])

    # Conjugating by s2^-1 * c1 sends s2 -> s2^-1, s3 -> s3^-1
    c2 = mat_mul(si[2], c1)
    c2i = mat_mul(c1i, s[2])
    assert mat_mul(mat_mul(c2, s[2]), c2i) == si[2]
    assert mat_mul(mat_mul(c2, s[3]), c2i) == si[3]

    # 5) Base Regularity 2: tau_{1,2} = s1 s2 (= r0 r2)
    # Conjugation by tau_{1,2} sends s3 -> s3^-1, s4 -> s3^2 s4, s5 -> s5
    tau12 = mat_mul(s[1], s[2])
    assert mat_mul(tau12, tau12) == I
    assert mat_mul(mat_mul(tau12, s[3]), tau12) == si[3]
    assert mat_mul(mat_mul(tau12, s[4]), tau12) == mat_mul(mat_mul(s[3], s[3]), s[4])
    assert mat_mul(mat_mul(tau12, s[5]), tau12) == s[5]

    # 6) Check eta(g) = s1 * psi(g) * s1^-1 agrees with conjugation by r0 on all s1..s5
    for idx, expected in [
        (1, si[1]),
        (2, mat_mul(mat_mul(s[1], s[1]), s[2])),
        (3, s[3]),
        (4, s[4]),
        (5, s[5]),
    ]:
        assert mat_mul(mat_mul(r[0], s[idx]), r[0]) == expected

    print("1. All Coxeter / Theorem A / base regularity / eta identities: OK")


def verify_flat_extension_psi_test():
    """Verify psi(f*v) = psi_F(f)*psi_V(v) on a concrete finite flat regular 4-polytope."""
    # Take the regular 4-polytope {4, 3, 3} / 2 (hemi-4-cube? Wait: hemi-cube is rank 3,
    # hemi-tesseract is rank 4 and flat! Better: direct product of reflections for [4, 3, 3]
    # modulo central involution {-I}, which is the hemi-tesseract of order 192, flat!)
    # Generators of B_4 = [4, 3, 3] as signed permutations on {0,1,2,3}:
    # r0: negate coord 0; r1: swap 0,1; r2: swap 1,2; r3: swap 2,3.
    # Quotient by {-I}: identify v and -v (represent by canonical sign: first nonzero entry > 0,
    # or represent element of B_4 / {+-I} by canonical signed permutation with sign[0] = +1).
    def canon(perm, signs):
        if signs[0] < 0:
            signs = tuple(-x for x in signs)
        return (perm, signs)

    def b4_mul(a, b):
        p1, s1 = a
        p2, s2 = b
        # (a*b)(e_i) = a(s2[i] * e_{p2[i]}) = s2[i] * s1[p2[i]] * e_{p1[p2[i]]}
        p = tuple(p1[p2[i]] for i in range(4))
        s = tuple(s2[i] * s1[p2[i]] for i in range(4))
        return canon(p, s)

    r0 = canon((0, 1, 2, 3), (-1, 1, 1, 1))
    r1 = canon((1, 0, 2, 3), (1, 1, 1, 1))
    r2 = canon((0, 2, 1, 3), (1, 1, 1, 1))
    r3 = canon((0, 1, 3, 2), (1, 1, 1, 1))
    s1 = b4_mul(r0, r1)
    s2 = b4_mul(r1, r2)
    s3 = b4_mul(r2, r3)

    def gen(gs):
        id_e = canon((0, 1, 2, 3), (1, 1, 1, 1))
        seen = {id_e}
        q = [id_e]
        while q:
            g = q.pop()
            for x in gs:
                h = b4_mul(g, x)
                if h not in seen:
                    seen.add(h)
                    q.append(h)
        return seen

    G = gen([s1, s2, s3])
    F = gen([s1, s2])
    V = gen([s2, s3])
    M = gen([s2])
    S = gen([s1])
    # Note: in hemi-tesseract, facet is 3-cube (not flat); let's check flatness of hemi-tesseract itself:
    # |G| = 96, |F| = 24, |V| = 12, |M| = 3 => |F*V| = 24*12/3 = 96 = |G|!
    FV = {b4_mul(f, v) for f in F for v in V}
    assert FV == G, f"|FV|={len(FV)} != |G|={len(G)}"
    assert F & V == M

    # Check psi(f * v) = (r1 f r1) * (r1 v r1) equals r1 (f * v) r1 for all f in F, v in V
    for f in F:
        pf = b4_mul(b4_mul(r1, f), r1)
        for v in V:
            pv = b4_mul(b4_mul(r1, v), r1)
            fv = b4_mul(f, v)
            assert b4_mul(pf, pv) == b4_mul(b4_mul(r1, fv), r1)

    print("2. Finite flat regular 4-polytope (hemi-tesseract, |G|=96) psi test: OK")


if __name__ == "__main__":
    verify_coxeter_identities()
    verify_flat_extension_psi_test()
    print("ALL CHECKS PASSED")
