/- ConventionWitness.lean — the integer quaternion product and its
   left-multiplication table, with kernel-evaluated witnesses fixing the
   multiplication convention:
       Lmat p * Lmat q = Lmat (qmul p q)
   holds for Mathlib's standard row-column matrix product (and the flipped
   order fails on a non-commuting pair).  The Cayley--Dickson doubling in
   Oct18Table.lean is built from `qmulZ` below. -/
import Mathlib.Data.Matrix.Basic

namespace OctoRank.Witness

/-- ℤ-entry left-multiplication table, same layout as Tau7.lean's `Lmat`. -/
def LmatZ (q : Fin 4 → ℤ) : Fin 4 → Fin 4 → ℤ :=
  ![![q 0, -q 1, -q 2, -q 3],
    ![q 1,  q 0, -q 3,  q 2],
    ![q 2,  q 3,  q 0, -q 1],
    ![q 3, -q 2,  q 1,  q 0]]

def qmulZ (p q : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![p 0*q 0 - p 1*q 1 - p 2*q 2 - p 3*q 3,
    p 0*q 1 + p 1*q 0 + p 2*q 3 - p 3*q 2,
    p 0*q 2 - p 1*q 3 + p 2*q 0 + p 3*q 1,
    p 0*q 3 + p 1*q 2 - p 2*q 1 + p 3*q 0]

/-- Part 1: hand-rolled standard row-column product. -/
def mulStd (A B : Fin 4 → Fin 4 → ℤ) : Fin 4 → Fin 4 → ℤ :=
  fun i j => ∑ k, A i k * B k j

def eqTab (A B : Fin 4 → Fin 4 → ℤ) : Bool :=
  decide (∀ i j, A i j = B i j)

/-- Generic test quaternions (all coords nonzero, non-commuting pair). -/
def p₀ : Fin 4 → ℤ := ![2, 3, 5, 7]
def q₀ : Fin 4 → ℤ := ![11, -13, 17, -19]

-- WITNESS 1a (core semantics): as-written convention, generic pair.
#eval eqTab (mulStd (LmatZ p₀) (LmatZ q₀)) (LmatZ (qmulZ p₀ q₀))  -- expect: true
-- WITNESS 1b: flipped convention must FAIL on a non-commuting pair.
#eval eqTab (mulStd (LmatZ q₀) (LmatZ p₀)) (LmatZ (qmulZ p₀ q₀))  -- expect: false
-- WITNESS 1c: basis sanity, i * j = k.
#eval eqTab (mulStd (LmatZ ![0,1,0,0]) (LmatZ ![0,0,1,0]))
            (LmatZ (qmulZ ![0,1,0,0] ![0,0,1,0]))                 -- expect: true

/-- Part 2: the same question of Mathlib's `Matrix` `*` (what Tau7 uses). -/
def LmatM (q : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of (LmatZ q)

-- WITNESS 2a: Mathlib product, as-written convention, generic pair.
#eval decide (LmatM p₀ * LmatM q₀ = LmatM (qmulZ p₀ q₀))          -- expect: true
-- WITNESS 2b: flipped convention on the same pair.
#eval decide (LmatM q₀ * LmatM p₀ = LmatM (qmulZ p₀ q₀))          -- expect: false
-- WITNESS 2c: Clifford relations Li² = Lj² = −1, LiLj = −LjLi.
#eval decide (LmatM ![0,1,0,0] * LmatM ![0,1,0,0] = -1
           ∧ LmatM ![0,0,1,0] * LmatM ![0,0,1,0] = -1
           ∧ LmatM ![0,1,0,0] * LmatM ![0,0,1,0]
             = -(LmatM ![0,0,1,0] * LmatM ![0,1,0,0]))            -- expect: true

end OctoRank.Witness
