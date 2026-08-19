# Bounds on the real tensor rank of octonion multiplication

Lean 4 formalization and certificates for the paper *Bounds on the real tensor
rank of octonion multiplication* ([arXiv link](https://arxiv.org/abs/2608.16649)). For the structure tensor
`T_O` of octonion multiplication in `ℝ⁸ ⊗ ℝ⁸ ⊗ ℝ⁸`,

```
18 ≤ rank_ℝ(T_O) ≤ 25.
```

The lower bound is proved in Lean 4, accepted by the kernel with no `sorry`.
The upper bound combines a Lean existence theorem with a Krawczyk certificate
whose inequalities are checked in exact rational arithmetic. The same method
gives `rank_ℝ(τ) = 7` for the three-slice quaternion tensor `τ`.

## Contents

| Path | Role |
|---|---|
| `OctoRank/Oct18.lean` | `oct_rank_ge_eighteen` / `eighteen_le_slicesRank_T_O` : `18 ≤ rank(T_O)` |
| `OctoRank/Tau7.lean` | `tau_rank_ge_seven` / `seven_le_slicesRank_tau` : `7 ≤ rank(τ)` |
| `OctoRank/Krawczyk.lean` | existence theorem: a valid certificate yields an exact decomposition |
| `OctoRank/` supporting modules | pencil rank bound, substitution lemma, octonion multiplication table, shared definitions |
| `certs/rank25_cert/` | rank-25 Krawczyk certificate for `T_O` |
| `certs/tower_cert/tau_r7/` | rank-7 Krawczyk certificate for `τ` |
| `verify/verify_octonion_exact.py` | checks the `T_O` certificate (exact rational) |
| `verify/verify_tau_exact.py` | checks the `τ` certificate (exact rational) |

## Reproduce the lower bound

```bash
elan toolchain install $(cat lean-toolchain)
lake exe cache get
lake build
```

The octonion multiplication table is entered explicitly in `Oct18Table.lean`;
its agreement with the Cayley–Dickson construction and the norm identities is
checked there by `#eval` (outside the kernel). What the lower bound actually
consumes — the composition identity `L_x̄ L_x = N(x)I` and its polarization —
is proved as theorems over that table, for all `x`, in `Oct18Identities.lean`.
To audit the axioms:

```bash
printf 'import OctoRank\n#print axioms OctoRank.oct_rank_ge_eighteen\n#print axioms OctoRank.eighteen_le_slicesRank_T_O\n#print axioms OctoRank.tau_rank_ge_seven\n#print axioms OctoRank.seven_le_slicesRank_tau\n' > Audit.lean
lake env lean Audit.lean
# all report: [propext, Classical.choice, Quot.sound]
```

## Reproduce the upper bound

```bash
pip install numpy sympy
python verify/verify_octonion_exact.py  # exact rational: K = 0.319557, every margin a strictly positive rational, worst 6.8e-7 at radius 1e-6
python verify/verify_tau_exact.py       # exact rational: K = 0.005352, every margin a strictly positive rational, worst 9.9e-6 at radius 1e-5
```

## Scope of the formalization

The two lower bounds and the Krawczyk existence theorem are proved in Lean. The
one step outside the Lean kernel is the evaluation of the certificate
inequalities for the rank-25 certificate (~2.6 × 10⁵ rational entries); this is
done in exact rational arithmetic — every margin is a strictly positive rational,
so the conclusion carries no floating-point dependence — but by the verification
scripts rather than inside the kernel.
