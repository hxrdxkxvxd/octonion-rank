/- Oct18Defs.lean — octonion multiplication over ℝ, its left-multiplication
   matrix `Lmat8`, and the tensor T_O, defined from the structure tables
   (octoIdx/octoSign) kernel-checked in Oct18Table.lean.
   Slice-matrix convention: (Lmat8 x) c b = (x · e_b)_c. -/
import OctoRank.Defs
import OctoRank.Oct18Table

open Matrix

namespace OctoRank

/-- ℝ-cast structure tensor: (e_p · e_b)_c. -/
def octoTabR (p b c : Fin 8) : ℝ :=
  if Oct18.octoIdx p b = c then (Oct18.octoSign p b : ℝ) else 0

/-- Octonion left-multiplication matrix over ℝ (column b = x · e_b). -/
def Lmat8 (x : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun c b => ∑ p, octoTabR p b c * x p

/-- Octonion conjugation. -/
def conj8 (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i => if i = 0 then x 0 else -(x i)

/-- The octonion norm (sum of squares). -/
def N8 (x : Fin 8 → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Euclidean inner product on ℝ⁸. -/
def inn8 (x y : Fin 8 → ℝ) : ℝ := ∑ i, x i * y i

/-- Standard basis vectors of ℝ⁸. -/
def e8R (i : Fin 8) : Fin 8 → ℝ := fun j => if i = j then 1 else 0

/-- THE octonion multiplication tensor, as its A-slice family:
    slice p is left multiplication by e_p. -/
def T_O : Fin 8 → Matrix (Fin 8) (Fin 8) ℝ := fun p => Lmat8 (e8R p)

end OctoRank
