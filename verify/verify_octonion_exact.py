"""verify_octonion_exact.py — RIGOROUS (exact rational) Krawczyk verification of
the stored rank-25 certificate for the octonion multiplication tensor T_O,
establishing rank_R(T_O) <= 25 with no dependence on floating-point rounding.

Method. The stored factor matrices A, B, C, the preconditioner Y, and the free
set S are read as exact dyadic rationals (each float64 is an exact dyadic). The
Krawczyk contraction/inclusion radii off, rs0, rs1, rs2 are formed in exact
rational arithmetic and the degree-3 test

    RAD - (off_e + RAD*rs0_e + RAD^2*rs1_e + RAD^3*rs2_e) > 0   for every e

is checked exactly. Y need not be the exact inverse of the Jacobian: Krawczyk
is valid for any preconditioner whose inequalities hold, and the stored Y
satisfies ||I - Y J_sel|| ~ 1e-10. If every margin is a strictly positive
rational, the Krawczyk operator maps the box strictly into itself, so an exact
rank-25 decomposition of T_O exists in the box; hence rank_R(T_O) <= 25.

The 512x512 exact matrix products are done by scaling each dyadic matrix to an
integer matrix over a common power-of-two denominator, multiplying exactly with
numpy big-integer (object) matmul, and dividing back.

Run: python verify/verify_octonion_exact.py
"""
import numpy as np
from fractions import Fraction
from octonion_core import octonion_tensor, verify_octonion_tensor

Q = lambda v: Fraction(float(v))


def to_int_scaled(M):
    """Dyadic-rational matrix -> (integer object matrix, common denominator)."""
    D = 1
    for f in M.ravel():
        d = f.denominator
        assert d & (d - 1) == 0, f"non-dyadic denominator {d}"  # power of two
        if d > D and d % D == 0:      # dyadic: denominators are nested powers of 2
            D = d
    # D is now the max denominator; every entry * D is an exact integer.
    Mi = np.empty(M.shape, dtype=object)
    for idx, f in np.ndenumerate(M):
        Mi[idx] = f.numerator * (D // f.denominator)
    return Mi, D


def exact_matmul(M, N):
    """Exact product of two dyadic-rational matrices, returned as (int P, den)."""
    Mi, Dm = to_int_scaled(M)
    Ni, Dn = to_int_scaled(N)
    return Mi @ Ni, Dm * Dn           # P[i,j] / (Dm*Dn) is exact M@N


T = octonion_tensor()
_checks = verify_octonion_tensor(T)
assert all(_checks.values()), _checks
print("octonion table checks passed:", ", ".join(_checks))
d = "certs/rank25_cert"
A = np.array([[Q(v) for v in r] for r in np.loadtxt(f"{d}/A.csv", delimiter=",")], object)
B = np.array([[Q(v) for v in r] for r in np.loadtxt(f"{d}/B.csv", delimiter=",")], object)
C = np.array([[Q(v) for v in r] for r in np.loadtxt(f"{d}/C.csv", delimiter=",")], object)
Y = np.array([[Q(v) for v in r] for r in np.loadtxt(f"{d}/Y_preconditioner.csv", delimiter=",")], object)
S = np.loadtxt(f"{d}/S_indices.csv", delimiter=",").astype(int)

p, nb, nc = T.shape
r = A.shape[1]
M = T.size
Nv = (p + nb + nc) * r
offB, offC = p * r, (p + nb) * r
x = np.concatenate([A.ravel(), B.ravel(), C.ravel()])

# Exact Jacobian of the CP residual and the residual g0.
J = np.empty((M, Nv), object); J[:] = Fraction(0)
g0 = np.empty(M, object)
for i in range(p):
    for j in range(nb):
        for k in range(nc):
            e = (i * nb + j) * nc + k
            g0[e] = sum(A[i, s] * B[j, s] * C[k, s] for s in range(r)) - int(T[i, j, k])
            for s in range(r):
                J[e, i * r + s] += B[j, s] * C[k, s]
                J[e, offB + j * r + s] += A[i, s] * C[k, s]
                J[e, offC + k * r + s] += A[i, s] * B[j, s]
Jsel = J[:, S]

# Consistency of the stored preconditioner (exact).
print("checking stored Y inverts J_sel (exact) ...", flush=True)
P, den = exact_matmul(Y, Jsel)
resI = max(abs((den if e == c else 0) - int(P[e, c])) for e in range(M) for c in range(M))
print(f"  ||Y*J_sel - I||_inf = {float(Fraction(resI, den)):.2e}")
assert Fraction(resI, den) < Fraction(1, 10**6), "stored Y inconsistent with J[:, S]"

# off_e = |(Y g0)_e|   (exact)
print("forming off, rs0, rs1, rs2 exactly ...", flush=True)
off = np.array([abs(sum(Y[e, c] * g0[c] for c in range(M))) for e in range(M)], object)

# rs0_e = sum_c |I - Y J_sel|_{e,c}   (reuse P, den from the consistency step)
rs0 = np.array([Fraction(sum(abs((den if e == c else 0) - int(P[e, c])) for c in range(M)), den)
                for e in range(M)], object)

# W1[:,S], W2[:,S]  (degree-2 and degree-3 Krawczyk weight matrices)
free = np.zeros(Nv, bool); free[S] = True
absx = np.array([abs(v) for v in x], object)
W1 = np.empty((M, Nv), object); W1[:] = Fraction(0)
W2 = np.zeros((M, Nv), object)
for i in range(p):
    for j in range(nb):
        for k in range(nc):
            e = (i * nb + j) * nc + k
            for s in range(r):
                ia, jb, kc = i * r + s, offB + j * r + s, offC + k * r + s
                for col, o1, o2 in ((ia, jb, kc), (jb, ia, kc), (kc, ia, jb)):
                    W1[e, col] += (absx[o2] if free[o1] else 0) + (absx[o1] if free[o2] else 0)
                    W2[e, col] += int(free[o1] and free[o2])
absY = np.array([[abs(v) for v in row] for row in Y], object)
P1, den1 = exact_matmul(absY, W1[:, S])
P2, den2 = exact_matmul(absY, W2[:, S])
rs1 = np.array([Fraction(int(sum(P1[e, c] for c in range(M))), den1) for e in range(M)], object)
rs2 = np.array([Fraction(int(sum(P2[e, c] for c in range(M))), den2) for e in range(M)], object)

# Exact degree-3 Krawczyk test.
RAD = Fraction(1, 10**6)
# Uniform contraction constant K = sup over the box of the operator sup-norm of
# the Newton map's derivative (= max absolute row sum), all exact rationals.
K = max(rs0[e] + RAD * rs1[e] + RAD**2 * rs2[e] for e in range(M))
off_max = max(off)
# The three hypotheses of the Lean theorem krawczyk_exists_of_bounds, all exact:
#   (i)  K < 1                 (contraction; also gives max rs0 < 1, so I - Y*Jsel
#                               has operator norm < 1 and Y is injective)
#   (ii) off_max <= (1-K)*RAD  (Banach global margin / self-map)
#   (iii) every per-equation margin strictly positive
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
print("  => rank_R(T_O) <= 25 holds rigorously (no floating-point)."
      if ok else "  => NOT certified.")
import sys
sys.exit(0 if ok else 1)
