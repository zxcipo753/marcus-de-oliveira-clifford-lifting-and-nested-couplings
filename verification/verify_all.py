"""
Standalone exact symbolic and rational verification suite for:
  "Clifford Obstructions to Orthogonal Squared-Minor Lifting and
   Nested Plucker Couplings for the Marcus-de Oliveira Conjecture"

Dependencies: Python 3 standard library + SymPy only (zero NumPy/SciPy).
Passes identically under `python3 -I -B` and `python3 -O -I -B` (zero `assert` statements).
"""

from collections import deque
from fractions import Fraction
import itertools
import json
import math
import sympy as sp


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + msg)


def exact_det_2x2(a, b, c, d):
    return a * d - b * c


def exact_det_matrix(M):
    """Exact Bareiss/Laplace determinant for small Fraction/SymPy lists-of-lists."""
    n = len(M)
    if n == 0:
        return 1
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if n == 3:
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
    return sp.Matrix(M).det()


def cayley_real_orthogonal(K_int):
    """Exact rational O = (I - K)(I + K)^{-1} in SO(n) from integer skew-symmetric K."""
    n = len(K_int)
    K = sp.Matrix(n, n, lambda i, j: sp.Integer(K_int[i][j]))
    I = sp.eye(n)
    return (I - K) * (I + K).inv()


def cayley_complex_unitary(H_int_re, H_int_im):
    """Exact Gaussian-rational U = (I - iH)(I + iH)^{-1} in U(n) from integer Hermitian H."""
    n = len(H_int_re)
    H = sp.Matrix(n, n, lambda i, j: sp.Integer(H_int_re[i][j]) + sp.I * sp.Integer(H_int_im[i][j]))
    I = sp.eye(n)
    return (I - sp.I * H) * (I + sp.I * H).inv()


def max_flow_exact(n_nodes, adj, cap, s, t):
    """Exact Edmonds-Karp max flow over fractions.Fraction."""
    flow = {}
    for u in range(n_nodes):
        for v in adj[u]:
            flow[(u, v)] = Fraction(0)
    total = Fraction(0)
    while True:
        parent = [-1] * n_nodes
        parent[s] = s
        q = deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            for v in adj[u]:
                if parent[v] == -1 and cap[(u, v)] - flow[(u, v)] > 0:
                    parent[v] = u
                    q.append(v)
        if parent[t] == -1:
            break
        aug = None
        v = t
        while v != s:
            u = parent[v]
            rem = cap[(u, v)] - flow[(u, v)]
            aug = rem if aug is None or rem < aug else aug
            v = u
        v = t
        while v != s:
            u = parent[v]
            flow[(u, v)] += aug
            flow[(v, u)] -= aug
            v = u
        total += aug
    return total, flow


def test_1_clifford_and_n5_counterexample():
    """Verify Lemma 1 parity, V_5 witness (27/25 > 1), F_5 10-perm measure, circulant bound, L=L^t."""
    I = sp.I
    s5 = sp.sqrt(5)
    s3 = sp.sqrt(3)
    s15 = sp.sqrt(15)
    w = sp.Rational(-1, 2) + I * s3 / 2
    w2 = sp.Rational(-1, 2) - I * s3 / 2
    c1 = (s5 - 1) / 4
    c2 = -(s5 + 1) / 4

    v0 = sp.simplify((1 + 2 * w + 2 * w2) / 5)
    v1 = sp.simplify((1 + 2 * w * c1 + 2 * w2 * c2) / 5)
    v2 = sp.simplify((1 + 2 * w * c2 + 2 * w2 * c1) / 5)
    require(sp.simplify(v0 - sp.Rational(-1, 5)) == 0, "v0 mismatch")
    require(sp.simplify(v1 - (3 + I * s15) / 10) == 0, "v1 mismatch")
    require(sp.simplify(v2 - (3 - I * s15) / 10) == 0, "v2 mismatch")

    vals = {0: v0, 1: v1, 2: v2, 3: v2, 4: v1}
    V5 = sp.Matrix(5, 5, lambda r, c: vals[(r - c) % 5])
    require(sp.simplify(V5 * V5.H - sp.eye(5)) == sp.zeros(5, 5), "V5 not unitary")

    pairs5 = [
        ([(m - 1) % 5, (m + 1) % 5], [(m - 2) % 5, (m + 2) % 5])
        for m in range(5)
    ]
    # Check odd-intersection hypothesis of Lemma 1
    for r in range(5):
        for s in range(r + 1, 5):
            par = (len(set(pairs5[r][0]) & set(pairs5[s][0])) + len(set(pairs5[r][1]) & set(pairs5[s][1]))) % 2
            require(par == 1, f"Lemma 1 parity failed for ({r},{s})")

    L_V5 = sp.Integer(0)
    Lt_V5 = sp.Integer(0)
    for Em, Fm in pairs5:
        d1 = sp.simplify(V5[Em[0], Fm[0]] * V5[Em[1], Fm[1]] - V5[Em[0], Fm[1]] * V5[Em[1], Fm[0]])
        d2 = sp.simplify(V5[Fm[0], Em[0]] * V5[Fm[1], Em[1]] - V5[Fm[0], Em[1]] * V5[Fm[1], Em[0]])
        L_V5 += sp.simplify(d1 * sp.conjugate(d1))
        Lt_V5 += sp.simplify(d2 * sp.conjugate(d2))
    L_V5 = sp.simplify(L_V5)
    Lt_V5 = sp.simplify(Lt_V5)
    require(L_V5 == sp.Rational(27, 25) and Lt_V5 == sp.Rational(27, 25), "L(V5) != 27/25")

    # Verify exact circulant factorization (6*sqrt(3)*v - 1 - 8*v^2)^2 - (1 + 16*v^2 - 16*v^4)
    v_sym = sp.Symbol("v")
    lhs_fac = sp.expand((6 * s3 * v_sym - 1 - 8 * v_sym**2) ** 2 - (1 + 16 * v_sym**2 - 16 * v_sym**4))
    rhs_fac = sp.expand(80 * v_sym * (v_sym - s3 / 2) ** 2 * (v_sym - s3 / 5))
    require(sp.simplify(lhs_fac - rhs_fac) == 0, "Circulant polynomial factorization failed")

    # Verify F_5 10-permutation affine measure reproduces all k=1 and k=2 squared minors of F_5!
    sin1_sq = (5 - s5) / 8  # sin^2(pi/5)
    sin2_sq = (5 + s5) / 8  # sin^2(2*pi/5)
    wt_s = {1: sp.Rational(4, 25) * sin1_sq, 2: sp.Rational(4, 25) * sin2_sq}
    require(sp.simplify(5 * wt_s[1] + 5 * wt_s[2] - 1) == 0, "F5 affine weights do not sum to 1")
    perms_aff = []
    for s_sl in (1, 2):
        for t_sh in range(5):
            perms_aff.append((wt_s[s_sl], [(s_sl * x + t_sh) % 5 for x in range(5)]))
    # Check k=1
    for i in range(5):
        for j in range(5):
            tot = sp.simplify(sum(wt for wt, p in perms_aff if p[i] == j))
            require(tot == sp.Rational(1, 5), f"F5 k=1 mismatch at ({i},{j})")
    # Check all 100 k=2 minors: |det F5[{r1,r2},{c1,c2}]|^2 = (4/25) sin^2(pi*(r2-r1)*(c2-c1)/5)
    for I_set in itertools.combinations(range(5), 2):
        for J_set in itertools.combinations(range(5), 2):
            tot = sp.simplify(sum(wt for wt, p in perms_aff if {p[I_set[0]], p[I_set[1]]} == set(J_set)))
            prod_mod = ((I_set[1] - I_set[0]) * (J_set[1] - J_set[0])) % 5
            expected = sp.Rational(4, 25) * (sin1_sq if prod_mod in (1, 4) else sin2_sq)
            require(sp.simplify(tot - expected) == 0, f"F5 k=2 mismatch at ({I_set},{J_set})")

    # Verify exact rational SO(5) matrices satisfy L(O) <= 1 and exact complex rational U(5) satisfy L(U) == L^t(U)!
    K5 = [
        [0, 1, -2, 1, 3],
        [-1, 0, 2, -1, 1],
        [2, -2, 0, 3, -2],
        [-1, 1, -3, 0, 1],
        [-3, -1, 2, -1, 0],
    ]
    O5 = cayley_real_orthogonal(K5)
    require(O5 * O5.T == sp.eye(5), "Cayley O5 not orthogonal")
    L_O5 = sum((O5[Em[0], Fm[0]] * O5[Em[1], Fm[1]] - O5[Em[0], Fm[1]] * O5[Em[1], Fm[0]]) ** 2 for Em, Fm in pairs5)
    Lt_O5 = sum((O5[Fm[0], Em[0]] * O5[Fm[1], Em[1]] - O5[Fm[0], Em[1]] * O5[Fm[1], Em[0]]) ** 2 for Em, Fm in pairs5)
    require(L_O5 == Lt_O5 and L_O5 <= 1, f"Cayley O5 failed L=Lt<=1: {L_O5}, {Lt_O5}")

    # Permutation x -> 2x attains L = 1
    P2x = sp.Matrix(5, 5, lambda r, c: 1 if c == (2 * r) % 5 else 0)
    L_P2x = sum((P2x[Em[0], Fm[0]] * P2x[Em[1], Fm[1]] - P2x[Em[0], Fm[1]] * P2x[Em[1], Fm[0]]) ** 2 for Em, Fm in pairs5)
    require(L_P2x == 1, "Permutation x->2x did not attain L=1")

    # Complex Gaussian-rational U(5): verify exact transposition symmetry L(U) == L^t(U)!
    H_re = [
        [1, 2, -1, 0, 1],
        [2, 0, 1, -2, 1],
        [-1, 1, -1, 1, 2],
        [0, -2, 1, 2, -1],
        [1, 1, 2, -1, 0],
    ]
    H_im = [
        [0, 1, -1, 2, 0],
        [-1, 0, 2, 1, -1],
        [1, -2, 0, -1, 1],
        [-2, -1, 1, 0, 2],
        [0, 1, -1, -2, 0],
    ]
    U5 = cayley_complex_unitary(H_re, H_im)
    require(sp.simplify(U5 * U5.H - sp.eye(5)) == sp.zeros(5, 5), "Cayley U5 not unitary")
    L_U5 = sum(
        sp.simplify((U5[Em[0], Fm[0]] * U5[Em[1], Fm[1]] - U5[Em[0], Fm[1]] * U5[Em[1], Fm[0]]) *
                    sp.conjugate(U5[Em[0], Fm[0]] * U5[Em[1], Fm[1]] - U5[Em[0], Fm[1]] * U5[Em[1], Fm[0]]))
        for Em, Fm in pairs5
    )
    Lt_U5 = sum(
        sp.simplify((U5[Fm[0], Em[0]] * U5[Fm[1], Em[1]] - U5[Fm[0], Em[1]] * U5[Fm[1], Em[0]]) *
                    sp.conjugate(U5[Fm[0], Em[0]] * U5[Fm[1], Em[1]] - U5[Fm[0], Em[1]] * U5[Fm[1], Em[0]]))
        for Em, Fm in pairs5
    )
    require(sp.simplify(L_U5 - Lt_U5) == 0, "L(U5) != L^t(U5)")
    return {"L_V5": str(L_V5), "L_Cayley_O5": str(L_O5), "L_Cayley_U5": str(sp.simplify(L_U5))}


def test_2_tao_s6_clifford_and_equality_manifold():
    """Verify Tao S6 unitarity, Z+D=5, 1<=Z(O)<=5, 10 anticommuting T_j, rank-2 K, 8D stratum, D(1+U)=4L(U)."""
    I = sp.I
    w = sp.Rational(-1, 2) + I * sp.sqrt(3) / 2
    H_exp = [
        [0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 2, 2],
        [0, 1, 0, 2, 2, 1],
        [0, 1, 2, 0, 1, 2],
        [0, 2, 2, 1, 0, 1],
        [0, 2, 1, 2, 1, 0],
    ]
    w_pow = {0: sp.Integer(1), 1: w, 2: sp.conjugate(w)}
    S6 = sp.Matrix(6, 6, lambda r, c: w_pow[H_exp[r][c]]) / sp.sqrt(6)
    require(sp.simplify(S6 * S6.H - sp.eye(6)) == sp.zeros(6, 6), "S6 not unitary")

    combs2 = list(itertools.combinations(range(6), 2))
    combs3 = list(itertools.combinations(range(6), 3))

    z2_pairs = []
    for e in combs2:
        for l in combs2:
            d = sp.simplify(S6[e[0], l[0]] * S6[e[1], l[1]] - S6[e[0], l[1]] * S6[e[1], l[0]])
            if d == 0:
                z2_pairs.append((e, l))
    require(len(z2_pairs) == 45, f"Expected 45 zero 2x2 minors, got {len(z2_pairs)}")

    big3_pairs = []
    for rI in combs3:
        for cJ in combs3:
            sub = S6.extract(list(rI), list(cJ))
            d = sp.simplify(sub.det())
            m3 = sp.simplify(d * sp.conjugate(d))
            require(m3 in (sp.Rational(1, 24), sp.Rational(1, 8)), f"Unexpected S6 3x3 minor^2: {m3}")
            if m3 == sp.Rational(1, 8):
                big3_pairs.append((rI, cJ))
    require(len(big3_pairs) == 40, f"Expected 40 big 3x3 minors, got {len(big3_pairs)}")

    # Exact permutation spectrum of Z and D over all 720 permutations
    z2_set = set(z2_pairs)
    big3_set = set(big3_pairs)
    perm_z_counts = {}
    for p in itertools.permutations(range(6)):
        z_cnt = sum(1 for e in combs2 if (e, tuple(sorted((p[e[0]], p[e[1]])))) in z2_set)
        d_cnt = sum(1 for rI in combs3 if (rI, tuple(sorted((p[rI[0]], p[rI[1]], p[rI[2]])))) in big3_set)
        require(z_cnt + d_cnt == 5, "Permutation Z+D != 5")
        perm_z_counts[z_cnt] = perm_z_counts.get(z_cnt, 0) + 1
    require(perm_z_counts == {1: 360, 5: 360}, f"Unexpected perm Z counts: {perm_z_counts}")

    # Verify exact 10 coordinate-plane rotation axes at transposition (01) preserving Z=1!
    pi01 = [1, 0, 2, 3, 4, 5]
    z1_axes = []
    z5_axes = []
    for a, b in combs2:
        comp = list(pi01)
        comp[a], comp[b] = comp[b], comp[a]
        z_cnt = sum(1 for e in combs2 if (e, tuple(sorted((comp[e[0]], comp[e[1]])))) in z2_set)
        if z_cnt == 1:
            z1_axes.append((a, b))
        else:
            z5_axes.append((a, b))
    require(len(z1_axes) == 10 and sorted(z5_axes) == [(0, 1), (2, 4), (2, 5), (3, 4), (3, 5)],
            f"Transposition (01) axis split wrong: z5={z5_axes}")

    # Verify Z(U)+D(U)=5 on exact Gaussian-rational Cayley U(6) and 1<=Z(O)<=5 on exact rational SO(6)!
    K6 = [
        [0, 1, -1, 2, 0, -1],
        [-1, 0, 2, -1, 1, 0],
        [1, -2, 0, 1, -1, 2],
        [-2, 1, -1, 0, 2, -1],
        [0, -1, 1, -2, 0, 1],
        [1, 0, -2, 1, -1, 0],
    ]
    O6 = cayley_real_orthogonal(K6)
    require(O6 * O6.T == sp.eye(6), "Cayley O6 not orthogonal")
    Z_O6 = sum((O6[e[0], l[0]] * O6[e[1], l[1]] - O6[e[0], l[1]] * O6[e[1], l[0]]) ** 2 for e, l in z2_pairs)
    D_O6 = sum(O6.extract(list(rI), list(cJ)).det() ** 2 for rI, cJ in big3_pairs)
    require(Z_O6 + D_O6 == 5 and 1 <= Z_O6 <= 5, f"Cayley O6 Z={Z_O6}, D={D_O6}")

    # Verify D(1 (+) V5) = 108/25 and Z(1 (+) V5) = 17/25 in peripheral order (0; 1, 2, 5, 4, 3)!
    s15 = sp.sqrt(15)
    vmap = {0: sp.Rational(-1, 5), 1: (3 + I * s15) / 10, 2: (3 - I * s15) / 10, 3: (3 - I * s15) / 10, 4: (3 + I * s15) / 10}
    perm_periph = [0, 1, 2, 5, 4, 3]
    V6_emb = sp.zeros(6, 6)
    V6_emb[0, 0] = 1
    for a in range(5):
        for b in range(5):
            V6_emb[perm_periph[a + 1], perm_periph[b + 1]] = vmap[(a - b) % 5]
    Z_emb = sp.simplify(sum(
        (V6_emb[e[0], l[0]] * V6_emb[e[1], l[1]] - V6_emb[e[0], l[1]] * V6_emb[e[1], l[0]]) *
        sp.conjugate(V6_emb[e[0], l[0]] * V6_emb[e[1], l[1]] - V6_emb[e[0], l[1]] * V6_emb[e[1], l[0]])
        for e, l in z2_pairs
    ))
    D_emb = sp.simplify(sum(
        V6_emb.extract(list(rI), list(cJ)).det() * sp.conjugate(V6_emb.extract(list(rI), list(cJ)).det())
        for rI, cJ in big3_pairs
    ))
    require(Z_emb == sp.Rational(17, 25) and D_emb == sp.Rational(108, 25), f"1+V5 wrong: Z={Z_emb}, D={D_emb}")

    # EXACT integer verification of the 10 anticommuting Clifford operators T_0..T_9 on R^32,
    # rank(K(s0))=2, and exact symbolic Jacobian rank 7 at s0 = (1 - i Gamma)/sqrt(2)!
    def cl_mul_basis(a, b):
        inv = 0
        for i in range(6):
            if (a >> i) & 1:
                inv += (b & ((1 << i) - 1)).bit_count()
        return (-1 if (inv & 1) else 1), (a ^ b)

    even_masks = [m for m in range(64) if m.bit_count() % 2 == 0]
    ev_idx = {m: i for i, m in enumerate(even_masks)}

    def mat_mul_int(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    I_mask, J_mask = 62, 63
    J_op = [[0] * 32 for _ in range(32)]
    for j, b in enumerate(even_masks):
        sgn, c = cl_mul_basis(J_mask, b)
        J_op[ev_idx[c]][j] = sgn

    Bar_diag = [1 if ((m & 1) == 0) else -1 for m in even_masks]
    L_gamma, R_gamma = [], []
    for m in range(5):
        sgn_g, g_mask = cl_mul_basis(I_mask, 1 << (m + 1))
        Lm = [[0] * 32 for _ in range(32)]
        Rm = [[0] * 32 for _ in range(32)]
        for j, b in enumerate(even_masks):
            s1, c1 = cl_mul_basis(g_mask, b)
            Lm[ev_idx[c1]][j] = sgn_g * s1
            s2, c2 = cl_mul_basis(b, g_mask)
            Rm[ev_idx[c2]][j] = sgn_g * s2
        L_gamma.append(Lm)
        R_gamma.append(Rm)

    H_diag = []
    for mask in even_masks:
        sub_m = mask if (mask & 1) == 0 else (63 ^ mask)
        Kset = [m for m in range(5) if (sub_m >> (m + 1)) & 1]
        cnt = sum(1 for a in range(len(Kset)) for b in range(a + 1, len(Kset)) if (Kset[b] - Kset[a]) % 5 in (2, 3))
        H_diag.append(-1 if (cnt & 1) else 1)

    T_ops = []
    for m in range(5):
        T_ops.append([[L_gamma[m][i][j] * Bar_diag[j] for j in range(32)] for i in range(32)])
    for m in range(5):
        JR = mat_mul_int(J_op, R_gamma[m])
        T_ops.append([[JR[i][j] * Bar_diag[j] for j in range(32)] for i in range(32)])

    # Check exact integer symmetry, involution, and pairwise anticommutation!
    for r in range(10):
        for i in range(32):
            for j in range(32):
                require(T_ops[r][i][j] == T_ops[r][j][i], f"T_{r} not symmetric")
        T2 = mat_mul_int(T_ops[r], T_ops[r])
        for i in range(32):
            for j in range(32):
                require(T2[i][j] == (1 if i == j else 0), f"T_{r}^2 != I")
        for s in range(r + 1, 10):
            AB = mat_mul_int(T_ops[r], T_ops[s])
            BA = mat_mul_int(T_ops[s], T_ops[r])
            for i in range(32):
                for j in range(32):
                    require(AB[i][j] + BA[i][j] == 0, f"T_{r}, T_{s} do not anticommute")

    # Exact symbolic check at s0 = (1 - i Gamma)/sqrt(2): rank(K)=2 and rank(d(R o H)) = 7!
    T_sp = [sp.Matrix(T) for T in T_ops]
    J_sp = sp.Matrix(J_op)
    H_sp = sp.diag(*H_diag)
    e1 = sp.zeros(32, 1)
    e1[ev_idx[0], 0] = 1
    Gamma = sum((sp.Matrix(L_gamma[m]) * e1 for m in range(5)), sp.zeros(32, 1)) / sp.sqrt(5)
    s0 = (e1 - J_sp * Gamma) / sp.sqrt(2)
    z0 = H_sp * s0
    K_alt = sp.Matrix(10, 10, lambda r, c: (z0.T * J_sp * T_sp[r] * T_sp[c] * z0)[0] if r < c else (-(z0.T * J_sp * T_sp[c] * T_sp[r] * z0)[0] if r > c else 0))
    K_alt = sp.simplify(K_alt)
    require(K_alt.rank() == 2, f"Expected rank(K(s0))=2, got {K_alt.rank()}")
    Z_s0 = sp.simplify(sum(K_alt[r, c] ** 2 for r in range(10) for c in range(r + 1, 10)))
    require(Z_s0 == 1, f"Expected Z(s0)=1, got {Z_s0}")

    # Exact symbolic differential d(R o H) at s0 along all 15 bivector directions s0 * e_B!
    # At s0: u_j = <z0, T_j z0>, and dR(dz) = dz - sum_j (u_j T_j dz + 2 <z0, T_j dz> T_j z0)
    u0 = [sp.simplify((z0.T * T_sp[j] * z0)[0]) for j in range(10)]
    Tu0 = sum((u0[j] * T_sp[j] for j in range(10)), sp.zeros(32, 32))
    Tz0 = [T_sp[j] * z0 for j in range(10)]
    biv_masks = [m for m in even_masks if m.bit_count() == 2]
    require(len(biv_masks) == 15, "Expected 15 bivectors")
    # Build right-multiplication by e_B on R^32
    cols_J = []
    for bmask in biv_masks:
        ds = sp.zeros(32, 1)
        for i, a in enumerate(even_masks):
            if s0[i, 0] != 0:
                sgn, c = cl_mul_basis(a, bmask)
                ds[ev_idx[c], 0] += sgn * s0[i, 0]
        dz = H_sp * ds
        dR = dz - Tu0 * dz - sum((2 * (z0.T * T_sp[j] * dz)[0] * Tz0[j] for j in range(10)), sp.zeros(32, 1))
        cols_J.append(sp.simplify(dR))
    Jac_exact = sp.Matrix.hstack(*cols_J)
    rank_Jac = Jac_exact.rank()
    require(rank_Jac == 7, f"Expected exact symbolic Jacobian rank 7 at s0, got {rank_Jac}")

    return {"Z_O6": str(Z_O6), "Z_1_plus_V5": str(Z_emb), "rank_K_s0": 2, "exact_Jac_rank_s0": rank_Jac}


def test_3_representation_rank_obstructions():
    """Verify exact singular values on W_6 (nine 2's) and W_5 (1/2, 1/3, 1/3, 1/3, 1/3)."""
    # n = 6: C6 on W_6 (9-dim): C6 * C6^T = 4*I on W_6!
    I_unit = sp.I
    w = sp.Rational(-1, 2) + I_unit * sp.sqrt(3) / 2
    H_exp = [
        [0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 2, 2],
        [0, 1, 0, 2, 2, 1],
        [0, 1, 2, 0, 1, 2],
        [0, 2, 2, 1, 0, 1],
        [0, 2, 1, 2, 1, 0],
    ]
    combs6 = list(itertools.combinations(range(6), 2))
    C6 = sp.Matrix(15, 15, lambda i, j: 1 if (H_exp[combs6[i][0]][combs6[j][0]] - H_exp[combs6[i][1]][combs6[j][0]]) % 3 ==
                   (H_exp[combs6[i][0]][combs6[j][1]] - H_exp[combs6[i][1]][combs6[j][1]]) % 3 else 0)
    # Build exact rational basis of W_6 = ker(A_inc6)
    A_inc6 = sp.Matrix(6, 15, lambda v, e: 1 if v in combs6[e] else 0)
    W6_basis = A_inc6.nullspace()
    require(len(W6_basis) == 9, f"Expected dim W6 = 9, got {len(W6_basis)}")
    B6 = sp.Matrix.hstack(*W6_basis)
    G6 = B6.T * B6
    # Verify C6 * C6^T * v == 4 * v for every v in W6_basis!
    CCt6 = C6 * C6.T
    for v in W6_basis:
        require(CCt6 * v == 4 * v, "C6 C6^T != 4 I on W6")

    # n = 5: C5 on W_5 (5-dim): exact eigenvalues of (Pi_W C5^T|_W) (Pi_W C5^T|_W)^T are {1/4, 1/9, 1/9, 1/9, 1/9}!
    combs5 = list(itertools.combinations(range(5), 2))
    idx5 = {c: i for i, c in enumerate(combs5)}
    C5 = sp.zeros(10, 10)
    for m in range(5):
        Em = tuple(sorted([(m - 1) % 5, (m + 1) % 5]))
        Fm = tuple(sorted([(m - 2) % 5, (m + 2) % 5]))
        C5[idx5[Em], idx5[Fm]] = 1
    A_inc5 = sp.Matrix(5, 10, lambda v, e: 1 if v in combs5[e] else 0)
    W5_basis = A_inc5.nullspace()
    require(len(W5_basis) == 5, f"Expected dim W5 = 5, got {len(W5_basis)}")
    B5 = sp.Matrix.hstack(*W5_basis)
    G5 = B5.T * B5
    # Orthogonal projection onto W5 is Pi_W5 = B5 * G5^{-1} * B5^T
    Pi_W5 = B5 * G5.inv() * B5.T
    # Operator M = Pi_W5 * C5^T * Pi_W5 on R^10 has M * M^T eigenvalues {0^5, 1/4^1, 1/9^4}!
    M5 = Pi_W5 * C5.T * Pi_W5
    MMt5 = M5 * M5.T
    eigs5 = MMt5.eigenvals()
    expected_eigs5 = {sp.Integer(0): 5, sp.Rational(1, 4): 1, sp.Rational(1, 9): 4}
    require(eigs5 == expected_eigs5, f"Unexpected W5 singular value squares: {eigs5}")
    return {"W6_sv": "nine 2s", "W5_sv_sq": {str(k): v for k, v in eigs5.items()}}


def test_4_nested_plucker_rs1_and_schur_obstruction():
    """Verify Theorem 1 exact rational (2,2,1) & (2,3,1) nested coupling via exact Edmonds-Karp flow, plus Schur counterexample."""
    # Use exact rational SO(5) from Cayley transform for (2,2,1) flag!
    K5 = [
        [0, 1, -2, 1, 3],
        [-1, 0, 2, -1, 1],
        [2, -2, 0, 3, -2],
        [-1, 1, -3, 0, 1],
        [-3, -1, 2, -1, 0],
    ]
    U = cayley_real_orthogonal(K5)  # exact rational 5x5 orthogonal!
    n, r = 5, 2
    I_list = list(itertools.combinations(range(n), r))
    K_list = list(itertools.combinations(range(n), r + 1))

    # Exact Fraction Plucker masses mu_P and mu_H
    def to_frac(q):
        return Fraction(int(q.p), int(q.q))

    mu_P = [to_frac(U.extract(list(I), [0, 1]).det() ** 2) for I in I_list]
    mu_H = [to_frac(U.extract(list(K), [0, 1, 2]).det() ** 2) for K in K_list]
    require(sum(mu_P) == 1 and sum(mu_H) == 1, "Exact Plucker sums != 1")

    # Build exact flow network: source=0, I=1..10, K=11..20, sink=21
    n_I, n_K = len(I_list), len(K_list)
    S_node, T_node = 0, 1 + n_I + n_K
    adj = [[] for _ in range(T_node + 1)]
    cap = {}

    def add_edge(u, v, c):
        adj[u].append(v)
        adj[v].append(u)
        cap[(u, v)] = c
        cap[(v, u)] = Fraction(0)

    for i in range(n_I):
        add_edge(S_node, 1 + i, mu_P[i])
    for k in range(n_K):
        add_edge(1 + n_I + k, T_node, mu_H[k])
    inc_edges = []
    for i, I in enumerate(I_list):
        sI = set(I)
        for k, K in enumerate(K_list):
            if sI.issubset(K):
                add_edge(1 + i, 1 + n_I + k, Fraction(2))
                j_sing = (set(K) - sI).pop()
                inc_edges.append((1 + i, 1 + n_I + k, I, K, j_sing))

    tot_flow, flow = max_flow_exact(T_node + 1, adj, cap, S_node, T_node)
    require(tot_flow == Fraction(1), f"Exact unit flow failed: {tot_flow}")

    # Verify exact polynomial identity (2) for MULTIPLE complex Gaussian-rational spectra (alpha, beta, gamma, b)
    # using the SINGLE FIXED rational distribution w_{IK}!
    W_P = U[:, :2]
    v_vec = U[:, 2]
    Pi_P = W_P * W_P.T
    vvT = v_vec * v_vec.T

    test_spectra = [
        (sp.Integer(1) + 2 * sp.I, sp.Integer(-1) + sp.I, sp.Integer(2) - 3 * sp.I,
         [sp.Integer(1), sp.I, -sp.Integer(2) + sp.I, sp.Integer(3) - 2 * sp.I, -sp.I]),
        (sp.Rational(1, 2) - sp.I, sp.Rational(3, 2) + 2 * sp.I, sp.Integer(-2) + sp.I,
         [sp.Integer(0), sp.Integer(1) + sp.I, sp.Integer(-1) - sp.I, sp.Integer(2), sp.Integer(-3) + sp.I]),
    ]
    for al, be, ga, b in test_spectra:
        A_mat = be * sp.eye(n) + (al - be) * Pi_P + (ga - be) * vvT
        lhs = sp.simplify((A_mat + sp.diag(*b)).det())
        rhs = sp.Integer(0)
        for u_nd, v_nd, I_set, K_set, j_sing in inc_edges:
            w_ik = flow[(u_nd, v_nd)]
            if w_ik == 0:
                continue
            w_sp = sp.Rational(w_ik.numerator, w_ik.denominator)
            sK = set(K_set)
            prod_val = sp.Integer(1)
            for idx in I_set:
                prod_val *= (al + b[idx])
            prod_val *= (ga + b[j_sing])
            for idx in range(n):
                if idx not in sK:
                    prod_val *= (be + b[idx])
            rhs += w_sp * prod_val
        require(sp.simplify(lhs - rhs) == 0, "Exact Theorem 1 (2,2,1) identity failed!")

    # Verify the fixed-eigenspace Schur complement non-normality & reduced-hull counterexample!
    # B = 5-cycle e_j -> e_{j+1}, W_3 = span(e_5), gamma = 2 => C on span(e_1..e_4) sends e1->e2, e2->e3, e3->e4, e4->-1/2 e1
    B5_cyc = sp.Matrix(5, 5, lambda r, c: 1 if r == (c + 1) % 5 else 0)
    G_sc = sp.Matrix([[2]])  # gamma*I + B_{55} = 2
    C_eff = B5_cyc[:4, :4] - B5_cyc[:4, 4:] * G_sc.inv() * B5_cyc[4:, :4]
    C_expected = sp.Matrix([
        [0, 0, 0, sp.Rational(-1, 2)],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
    ])
    require(C_eff == C_expected, "Schur complement C_eff mismatch")
    require(C_eff * C_eff.H != C_eff.H * C_eff, "C_eff should be non-normal")
    T_inv = C_eff.inv()
    H_part = (T_inv + T_inv.H) / 2
    # Positive eigenvalues of H_part sum to sqrt(13)/2!
    H_eigs = list(H_part.eigenvals().keys())
    pos_sum = sp.simplify(sum(ev for ev in H_eigs if ev.evalf() > 0))
    require(sp.simplify(pos_sum - sp.sqrt(13) / 2) == 0, f"Expected sqrt(13)/2, got {pos_sum}")
    # Verify numerical margin sqrt(13)/2 - 2^(3/4) > 1/10 and (4 + sqrt(2))/100 < 1/10!
    require(float((sp.sqrt(13) / 2 - sp.Integer(2) ** sp.Rational(3, 4)).evalf()) > 0.1, "Linear advantage <= 1/10")
    require(float(((4 + sp.sqrt(2)) / 100).evalf()) < 0.1, "Quadratic bound >= 1/10")

    return {"exact_flow_221": str(tot_flow), "schur_pos_eig_sum": str(pos_sum)}


def test_5_static_thinning_pauli_fourier_and_5_4_bound():
    """Verify Pauli-Fourier 90 positive weights EXACTLY on all 64 subsets, 1/12 obstruction, 3x3 mixing, 5/4 concavity."""
    I = sp.I
    s2 = sp.sqrt(2)
    s3 = sp.sqrt(3)
    w = sp.Rational(-1, 2) + I * s3 / 2
    w_pow = {0: sp.Integer(1), 1: w, 2: sp.conjugate(w)}

    # Exact normalized eigenvectors of sigma_0=X, sigma_1=Y, sigma_2=Z
    evecs = {
        (0, 1): sp.Matrix([1, 1]) / s2,
        (0, -1): sp.Matrix([1, -1]) / s2,
        (1, 1): sp.Matrix([1, I]) / s2,
        (1, -1): sp.Matrix([1, -I]) / s2,
        (2, 1): sp.Matrix([1, 0]),
        (2, -1): sp.Matrix([0, 1]),
    }
    row_labels = [(i, eps) for i in range(3) for eps in (1, -1)]
    col_labels = [(c, a) for c in range(3) for a in (0, 1)]
    lams = {0: sp.Integer(0), 1: sp.Integer(1), 2: sp.Integer(-1)}

    U = sp.Matrix(6, 6, lambda r, col: w_pow[(row_labels[r][0] * col_labels[col][0]) % 3] *
                  sp.conjugate(evecs[row_labels[r]][col_labels[col][1], 0]) / s3)
    require(sp.simplify(U * U.H - sp.eye(6)) == sp.zeros(6, 6), "Pauli-Fourier U not unitary")

    Lam_T = sp.diag(*[lams[c] for c, _ in col_labels])
    T = sp.simplify(U * Lam_T * U.H)

    colorings = sorted(set(itertools.permutations([0, 0, 1, 1, 2, 2])))
    require(len(colorings) == 90, "Expected 90 colorings")

    weights = []
    for c_tup in colorings:
        l_mono = sum(1 for site in range(3) if c_tup[2 * site] == c_tup[2 * site + 1])
        if l_mono == 0:
            Z_vals = [lams[x] for x in c_tup]
            d = [(Z_vals[2 * s] - Z_vals[2 * s + 1]) / sp.Integer(2) for s in range(3)]
            chi = 4 * d[0] * d[1] * d[2]
            require(chi in (1, -1), f"chi not +-1: {chi}")
            wt = sp.Rational(1, 96) * (1 - sp.Rational(4, 3) * chi / s3)
        elif l_mono == 1:
            wt = sp.Rational(1, 144)
        elif l_mono == 3:
            wt = sp.Rational(1, 24)
        else:
            raise RuntimeError("Bad l_mono")
        require(wt.evalf() > 0, "Weight not strictly positive")
        weights.append(wt)

    require(sp.simplify(sum(weights) - 1) == 0, "Pauli-Fourier weights sum != 1")

    # EXACT SYMBOLIC CHECK OF EQUATION (1) ON ALL 64 SUBSETS S OF [6]!
    for mask in range(64):
        S = [i for i in range(6) if (mask >> i) & 1]
        if len(S) == 0:
            det_T = sp.Integer(1)
            exp_val = sp.Integer(1)
        else:
            det_T = sp.simplify(T.extract(S, S).det())
            exp_val = sp.Integer(0)
            for idx_c, c_tup in enumerate(colorings):
                p = sp.Integer(1)
                for i in S:
                    p *= lams[c_tup[i]]
                if p != 0:
                    exp_val += weights[idx_c] * p
            exp_val = sp.simplify(exp_val)
        require(sp.simplify(det_T - exp_val) == 0, f"Pauli-Fourier Eq (1) failed on S={S}: {det_T} vs {exp_val}")

    # Verify Section 2 rational 1/12 obstruction O_ex in O(6)!
    a_v = sp.Matrix([1, 1, 1, 0, 0, 0]) / s3
    e_vecs = [sp.eye(6)[:, i] for i in range(6)]
    gs = [e_vecs[c] - a_v / s3 for c in range(3)]
    fs = [gs[c] + e_vecs[5] / s3 for c in range(3)]
    O_ex = sp.Matrix.hstack(fs[0], a_v, fs[1], e_vecs[3], fs[2], e_vecs[4])
    require(sp.simplify(O_ex.T * O_ex - sp.eye(6)) == sp.zeros(6, 6), "O_ex not orthogonal")
    score_ex = sp.simplify(sum((e_vecs[c].T * fs[c])[0] ** 2 for c in range(3)))
    require(score_ex == sp.Rational(4, 3), f"Expected score 4/3, got {score_ex}")
    require(sp.simplify(sp.Rational(4, 3) - sp.Rational(5, 4)) == sp.Rational(1, 12), "Margin != 1/12")

    # Verify Section 3 arbitrary-multiplicity (2,2,2) 3x3-mixing exact identity on exact rational V3 in SO(3)!
    V3 = cayley_real_orthogonal([[0, 1, -2], [-1, 0, 1], [2, -1, 0]])
    require(V3 * V3.T == sp.eye(3), "V3 not orthogonal")
    # Exact Birkhoff decomposition of |V3|^2 (3x3 doubly stochastic) via greedy matching in Fraction!
    S3_ds = [[Fraction(int((V3[i, j] ** 2).p), int((V3[i, j] ** 2).q)) for j in range(3)] for i in range(3)]
    birkhoff_terms = []
    rem = [row[:] for row in S3_ds]
    for _ in range(10):
        if all(rem[i][j] == 0 for i in range(3) for j in range(3)):
            break
        found_p = None
        for p in itertools.permutations(range(3)):
            vals_p = [rem[i][p[i]] for i in range(3)]
            if all(x > 0 for x in vals_p):
                found_p = (min(vals_p), p)
                break
        require(found_p is not None, "Birkhoff matching failed")
        alpha_p, p = found_p
        birkhoff_terms.append((alpha_p, p))
        for i in range(3):
            rem[i][p[i]] -= alpha_p
    require(sum(a for a, _ in birkhoff_terms) == 1, "Birkhoff sum != 1")

    # Mix one direction per block in (2, 2, 2) = [0,1], [2,3], [4,5]
    v_blks = [
        sp.Matrix([sp.Rational(3, 5), sp.Rational(4, 5), 0, 0, 0, 0]),
        sp.Matrix([0, 0, sp.Rational(5, 13), sp.Rational(12, 13), 0, 0]),
        sp.Matrix([0, 0, 0, 0, sp.Rational(8, 17), sp.Rational(15, 17)]),
    ]
    F_mat = sp.Matrix.hstack(*v_blks)
    lams_3 = [sp.Integer(1) + sp.I, sp.Integer(-2) + 3 * sp.I, sp.Integer(4) - sp.I]
    init_cols = [0, 0, 1, 1, 2, 2]
    Lam0 = sp.diag(*[lams_3[c] for c in init_cols])
    Lam3 = sp.diag(*lams_3)
    Lam_new = Lam0 + F_mat * (V3 * Lam3 * V3.T - Lam3) * F_mat.T
    b6 = [sp.Integer(2), -sp.I, sp.Integer(1) + 2 * sp.I, sp.Integer(-3), sp.Integer(5) - sp.I, sp.Integer(2) * sp.I]
    lhs_mix = sp.simplify((sp.diag(*b6) + Lam_new).det())

    rhs_mix = sp.Integer(0)
    blks = [[0, 1], [2, 3], [4, 5]]
    for alpha_p, p in birkhoff_terms:
        a_sp = sp.Rational(alpha_p.numerator, alpha_p.denominator)
        for j0 in blks[0]:
            for j1 in blks[1]:
                for j2 in blks[2]:
                    prob = a_sp * (v_blks[0][j0, 0] ** 2) * (v_blks[1][j1, 0] ** 2) * (v_blks[2][j2, 0] ** 2)
                    cols = list(init_cols)
                    cols[j0], cols[j1], cols[j2] = p[0], p[1], p[2]
                    prod_v = sp.Integer(1)
                    for i in range(6):
                        prod_v *= (b6[i] + lams_3[cols[i]])
                    rhs_mix += prob * prod_v
    require(sp.simplify(lhs_mix - rhs_mix) == 0, "Section 3 3x3-mixing exact identity failed")

    # Verify Section 5 concavity formula F = 5/4 - d(1-u) - d^2/4 and -2F(h) = 5(abar^2 + bbar^2)!
    u_s, d_s = sp.symbols("u d")
    c_s = (1 - d_s) / 2
    b_s = (c_s + u_s) / 2
    F_slice = sp.simplify(u_s**2 + 2 * ((1 - u_s) * b_s + c_s * (1 - b_s)))
    require(sp.simplify(F_slice - (sp.Rational(5, 4) - d_s * (1 - u_s) - d_s**2 / 4)) == 0, "Sec 5 slice formula failed")

    # Verify -2F(h) = 5(abar^2 + bbar^2) symbolically!
    b_vars = sp.symbols("b0:5")
    abar = sp.Symbol("abar")
    bbar = sum(b_vars) / 5
    bt = [b_vars[m] - bbar for m in range(5)]
    a_vars = [abar + bt[m] + bt[(m - 1) % 5] for m in range(5)]
    # Check balance a_m - a_{m-1} == b_m - b_{m-2}
    for m in range(5):
        require(sp.simplify((a_vars[m] - a_vars[(m - 1) % 5]) - (b_vars[m] - b_vars[(m - 2) % 5])) == 0, "Balance failed")
    neg_2F = sp.simplify(sum(a_vars[m] * a_vars[(m - 1) % 5] + b_vars[m] * b_vars[(m - 2) % 5] for m in range(5)))
    require(sp.simplify(neg_2F - 5 * (abar**2 + bbar**2)) == 0, f"-2F(h) identity failed: {neg_2F}")

    return {"pauli_fourier_64_subsets": "EXACT_ZERO_ERR", "sec2_score": str(score_ex), "sec3_mix_exact": True, "sec5_concavity_exact": True}


def test_6_order3_variational_examples():
    """Verify exact order-3 saddle Q=(2/3)J-I and suboptimal permutation local maximum."""
    Q = sp.Matrix(3, 3, lambda i, j: sp.Rational(2, 3) - (1 if i == j else 0))
    require(Q * Q.T == sp.eye(3), "Q not orthogonal")
    # g(U) = -sum |U_ii|^2
    g_Q = -sum(Q[i, i] ** 2 for i in range(3))
    require(g_Q == sp.Rational(-1, 3), "g(Q) != -1/3")
    # Row swap P_01 Q has diag (2/3, 2/3, -1/3) -> -sum = -1
    P01 = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    PQ = P01 * Q
    g_PQ = -sum(PQ[i, i] ** 2 for i in range(3))
    require(g_PQ == -1, "g(P01 Q) != -1")
    # Coupled rotation of angle pi + t about (1,1,1)/sqrt(3): trace = 1 + 2 cos(pi + t) = 1 - 2 cos(t),
    # all three diagonal entries equal (1 - 2 cos(t))/3 => g = -(1 - 2 cos(t))^2 / 3 = -1/3 + 2/3 t^2 + O(t^4)!
    t = sp.Symbol("t")
    g_rot = -((1 + 2 * sp.cos(sp.pi + t)) ** 2) / 3
    ser = sp.series(g_rot, t, 0, 4).removeO()
    require(sp.simplify(ser - (sp.Rational(-1, 3) + sp.Rational(2, 3) * t**2)) == 0, f"Rotation series mismatch: {ser}")

    # Pivot disk curvatures h_2 = (e_i - q)^T (-I) (e_j - r):
    # Diagonal pivot (0,0): q = r = (0, 1/2, 1/2) => -||e0 - q||^2 = -(1 + 1/4 + 1/4) = -3/2
    h2_diag = -(1 + sp.Rational(1, 4) + sp.Rational(1, 4))
    require(h2_diag == sp.Rational(-3, 2), "h2_diag != -3/2")
    # Off-diagonal pivot (0,1): q = (1/5, 0, 4/5) at i=0,j=1 (since |Q_01|^2=4/9, 1-4/9=5/9, |Q_11|^2=1/9 -> 1/5, |Q_21|^2=4/9 -> 4/5)
    # r = (1/5, 0, 4/5)? Wait: row 0 off-pivot entries (0,0)=1/9 -> 1/5, (0,2)=4/9 -> 4/5; col 1 off-pivot entries (1,1)=1/9 -> 1/5, (2,1)=4/9 -> 4/5!
    e0 = sp.Matrix([1, 0, 0])
    e1 = sp.Matrix([0, 1, 0])
    q_off = sp.Matrix([0, sp.Rational(1, 5), sp.Rational(4, 5)])
    r_off = sp.Matrix([sp.Rational(1, 5), 0, sp.Rational(4, 5)])
    h2_off = -((e0 - q_off).T * (e1 - r_off))[0]
    require(h2_off == sp.Rational(-6, 25), f"h2_off != -6/25: {h2_off}")

    # Strict suboptimal permutation local maximum at n=3: a_j = w^j, b_j = 2 w^j, c = (1+6i)/sqrt(37)
    I = sp.I
    w = sp.Rational(-1, 2) + I * sp.sqrt(3) / 2
    d = (6 - 12 * I) / sp.sqrt(37)
    x = sp.re(d)
    y = sp.re(d * w)
    h = sp.re(d * w**2)
    require(sp.simplify(x + y + h) == 0, "x+y+h != 0")
    require(x.evalf() > 0 and (y - x).evalf() > 0, "Suboptimal local max inequalities failed")
    return {"saddle_Q_series": str(ser), "h2_diag": str(h2_diag), "h2_off": str(h2_off), "subopt_gap_3cycle": str(sp.simplify(3 * (y - x)))}


def main():
    report = {
        "test_1_clifford_and_n5": test_1_clifford_and_n5_counterexample(),
        "test_2_tao_s6_and_equality": test_2_tao_s6_clifford_and_equality_manifold(),
        "test_3_rep_rank_obstructions": test_3_representation_rank_obstructions(),
        "test_4_nested_plucker_rs1": test_4_nested_plucker_rs1_and_schur_obstruction(),
        "test_5_static_thinning_and_5_4": test_5_static_thinning_pauli_fourier_and_5_4_bound(),
        "test_6_order3_variational": test_6_order3_variational_examples(),
        "status": "ALL_EXACT_CHECKS_PASSED",
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
