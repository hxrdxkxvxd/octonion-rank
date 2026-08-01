"""
Exact octonion multiplication tensor and sanity checks shared by the
verification scripts.

We build T_{ijk} with  e_i * e_j = sum_k T[i,j,k] e_k  via Cayley-Dickson doubling
(O = H (+) H l,  (a,b)(c,d) = (ac - conj(d) b, d a + b conj(c))).  Entries are
integers in {-1,0,1}, so T is defined over Z.  `verify_octonion_tensor` runs
sanity checks consistent with the octonion structure -- the unit, norm
multiplicativity, division, and (non)commutativity/associativity -- at fixed
and random test points.
"""

import numpy as np
from itertools import combinations


# ---------------------------------------------------------------------------
# Cayley-Dickson construction of the octonion tensor (integer entries)
# ---------------------------------------------------------------------------
def cd_conj(x):
    n = len(x)
    if n == 1:
        return x.copy()
    m = n // 2
    return np.concatenate([cd_conj(x[:m]), -x[m:]])


def cd_mul(x, y):
    n = len(x)
    if n == 1:
        return np.array([x[0] * y[0]])
    m = n // 2
    a, b = x[:m], x[m:]
    c, d = y[:m], y[m:]
    left = cd_mul(a, c) - cd_mul(cd_conj(d), b)
    right = cd_mul(d, a) + cd_mul(b, cd_conj(c))
    return np.concatenate([left, right])


def octonion_tensor():
    """T[i,j,k] with e_i e_j = sum_k T[i,j,k] e_k, integer entries."""
    T = np.zeros((8, 8, 8), dtype=np.int64)
    I8 = np.eye(8, dtype=np.int64)
    for i in range(8):
        for j in range(8):
            T[i, j, :] = cd_mul(I8[i], I8[j])
    return T


def verify_octonion_tensor(T):
    """Sanity checks: unit e_0, no zero divisors (all L_a, R_a invertible),
    norm multiplicativity, non-commutativity, non-associativity."""
    checks = {}
    # unit e_0
    e0 = np.zeros(8, dtype=np.int64); e0[0] = 1
    L0 = np.einsum("ijk,i->kj", T, e0)  # v -> e0*v
    R0 = np.einsum("ijk,j->ki", T, e0)  # u -> u*e0
    checks["e0_is_unit"] = np.array_equal(L0, np.eye(8)) and np.array_equal(R0, np.eye(8))
    # norm multiplicativity on random integer inputs
    rng = np.random.default_rng(0)
    oknorm = True
    for _ in range(50):
        x = rng.integers(-3, 4, 8); y = rng.integers(-3, 4, 8)
        p = np.einsum("ijk,i,j->k", T, x, y)
        oknorm &= int(p @ p) == int(x @ x) * int(y @ y)
    checks["norm_multiplicative"] = oknorm
    # no zero divisors over R: every nonzero real combo of left-mult slices invertible
    # (check: det of L_a as polynomial is N(a)^4>0; test many random a)
    okdiv = True
    for _ in range(50):
        a = rng.standard_normal(8)
        La = np.einsum("ijk,i->kj", T, a)
        Ra = np.einsum("ijk,j->ki", T, a)
        okdiv &= abs(np.linalg.det(La)) > 1e-9 and abs(np.linalg.det(Ra)) > 1e-9
    checks["division_algebra_over_R"] = okdiv
    # non-commutative, non-associative
    x = np.array([0,1,0,0,0,0,0,0]); y = np.array([0,0,1,0,0,0,0,0])
    xy = np.einsum("ijk,i,j->k", T, x, y)
    yx = np.einsum("ijk,i,j->k", T, y, x)
    checks["non_commutative"] = not np.array_equal(xy, yx)
    z = np.array([0,0,0,0,1,0,0,0])
    xy_z = np.einsum("ijk,i,j->k", T, xy, z)
    x_yz = np.einsum("ijk,i,j->k", T, x, np.einsum("ijk,i,j->k", T, y, z))
    checks["non_associative"] = not np.array_equal(xy_z, x_yz)
    return checks
