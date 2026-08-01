"""verify_tau_exact.py — RIGOROUS (exact rational) Krawczyk verification of the
rank-7 certificate for the quaternion pencil tensor tau, establishing
rank_R(tau) <= 7 with no floating-point rounding.

The certificate data (certs/tower_cert/tau_r7) is read as exact dyadic
rationals; the Krawczyk contraction and inclusion radii are formed and compared
in exact rational arithmetic (sympy.Rational). If every margin is a strictly
positive rational, the Krawczyk operator maps the box into its interior, so an
exact rank-7 decomposition exists in the box.

Run: python verify/verify_tau_exact.py
"""
import numpy as np, sympy as sp
from fractions import Fraction

Q = lambda x: sp.Rational(Fraction(float(x)))

# tau tensor: slices are left multiplication by the quaternions 1, i, j on
# H = R^4;  T[p, b, c] = (w_p * e_b)_c  with (w_0, w_1, w_2) = (1, i, j).
def qmul(a, b):
    p, q, r, s = a; t, u, v, w = b
    return (p*t - q*u - r*v - s*w, p*u + q*t + r*w - s*v,
            p*v - q*w + r*t + s*u, p*w + q*v - r*u + s*t)

E4 = [tuple(1 if k == m else 0 for k in range(4)) for m in range(4)]
tauT = np.zeros((3, 4, 4), dtype=int)
for pI, w in enumerate((E4[0], E4[1], E4[2])):
    for b in range(4):
        tauT[pI, b, :] = qmul(w, E4[b])

d = 'certs/tower_cert/tau_r7'
A = sp.Matrix([[Q(v) for v in row] for row in np.loadtxt(f'{d}/A.csv', delimiter=',')])
B = sp.Matrix([[Q(v) for v in row] for row in np.loadtxt(f'{d}/B.csv', delimiter=',')])
C = sp.Matrix([[Q(v) for v in row] for row in np.loadtxt(f'{d}/C.csv', delimiter=',')])
S = np.loadtxt(f'{d}/S_indices.csv', delimiter=',').astype(int).tolist()

p, nb, nc = tauT.shape; r = 7
M = p * nb * nc; Nv = (p + nb + nc) * r; offB, offC = p * r, (p + nb) * r
T = [[[sp.Integer(int(tauT[i, j, k])) for k in range(nc)] for j in range(nb)] for i in range(p)]

# exact Jacobian of the CP residual
J = sp.zeros(M, Nv)
for i in range(p):
    for j in range(nb):
        for k in range(nc):
            e = (i * nb + j) * nc + k
            for s in range(r):
                J[e, i * r + s]        += B[j, s] * C[k, s]
                J[e, offB + j * r + s] += A[i, s] * C[k, s]
                J[e, offC + k * r + s] += A[i, s] * B[j, s]
Jsel = J[:, S]
# Use the STORED preconditioner (exact dyadic rationals), not a recomputed
# inverse: Krawczyk is valid for any Y whose inequalities hold, so this checks
# the archived certificate directly. Consistency of the archive is asserted.
Yp = sp.Matrix([[Q(v) for v in row]
                for row in np.loadtxt(f'{d}/Y_preconditioner.csv', delimiter=',')])
resI = max(abs(v) for v in (Yp * Jsel - sp.eye(M)))
print(f"stored Y inverts Jsel: ||Y*Jsel - I||_inf = {float(resI):.2e}", flush=True)
assert resI < sp.Rational(1, 10**6), "stored Y inconsistent with J[:, S]"

g0 = sp.zeros(M, 1)
for i in range(p):
    for j in range(nb):
        for k in range(nc):
            e = (i * nb + j) * nc + k
            g0[e] = sum(A[i, s] * B[j, s] * C[k, s] for s in range(r)) - T[i][j][k]
off = [abs(v) for v in (Yp * g0)]

free = [idx in set(S) for idx in range(Nv)]
x = [None] * Nv
for i in range(p):
    for s in range(r): x[i * r + s] = A[i, s]
for j in range(nb):
    for s in range(r): x[offB + j * r + s] = B[j, s]
for k in range(nc):
    for s in range(r): x[offC + k * r + s] = C[k, s]

W1 = sp.zeros(M, Nv); W2 = sp.zeros(M, Nv)
for i in range(p):
    for j in range(nb):
        for k in range(nc):
            e = (i * nb + j) * nc + k
            for s in range(r):
                ia, jb, kc = i * r + s, offB + j * r + s, offC + k * r + s
                for col, o1, o2 in ((ia, jb, kc), (jb, ia, kc), (kc, ia, jb)):
                    W1[e, col] += (1 if free[o1] else 0) * abs(x[o2]) + (1 if free[o2] else 0) * abs(x[o1])
                    W2[e, col] += (1 if free[o1] else 0) * (1 if free[o2] else 0)

absY = Yp.applyfunc(abs)
ImYJ = (sp.eye(M) - Yp * Jsel).applyfunc(abs)
rs0 = [sum(ImYJ.row(e)) for e in range(M)]
rs1 = [sum((absY * W1[:, S]).row(e)) for e in range(M)]
rs2 = [sum((absY * W2[:, S]).row(e)) for e in range(M)]

RAD = sp.Rational(1, 100000)                   # 1e-5
# Same three exact hypotheses of krawczyk_exists_of_bounds as the octonion check.
K = max(rs0[e] + RAD * rs1[e] + RAD**2 * rs2[e] for e in range(M))
off_max = max(off)
contraction_ok = K < 1
banach_ok = off_max <= (1 - K) * RAD
worst = min(RAD - (off[e] + RAD * rs0[e] + RAD**2 * rs1[e] + RAD**3 * rs2[e])
            for e in range(M))
margins_ok = worst > 0

print(f"exact rational Krawczyk test at RAD = {float(RAD):.0e}:")
print(f"  uniform K = {float(K):.6f}   K < 1 (exact): {contraction_ok}")
print(f"  Banach form: off_max <= (1-K)*RAD (exact): {banach_ok}")
print(f"  all per-equation margins strictly positive: {margins_ok}"
      f"  (worst {float(worst):.3e})")

ok = contraction_ok and banach_ok and margins_ok
print("  => rank_R(tau) <= 7 holds rigorously (no floating-point)." if ok else "  => NOT certified.")
import sys
sys.exit(0 if ok else 1)
