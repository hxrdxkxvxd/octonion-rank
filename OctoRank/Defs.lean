/- Defs.lean — shared definitions: slice families, `IsSlicesOfRank`,
   `slicesRank`, `pencilRank`, and the quaternion left-multiplication
   matrix `Lmat`.  The rank predicates are parametric in the slice count k
   and the dimension n, so the quaternion (n = 4) and octonion (n = 8)
   developments share them.
   Convention: Lmat p * Lmat q = Lmat (qmul p q), with Mathlib's standard
   row-column matrix product (see ConventionWitness.lean). -/
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2

open Matrix

namespace OctoRank

/-- Rank-one k×n×n real slice families; a rank-≤r family is a sum of r
    triples.  Slices along the first (form) factor. -/
def IsSlicesOfRank {k n : ℕ} (r : ℕ) (S : Fin k → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (f : Fin r → Fin k → ℝ) (u v : Fin r → Fin n → ℝ),
    ∀ a, S a = ∑ s, (f s a) • vecMulVec (u s) (v s)

noncomputable def slicesRank {k n : ℕ} (S : Fin k → Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  sInf {r | IsSlicesOfRank r S}

/-- The 2-slice (matrix pencil) family. -/
def pencil {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Fin 2 → Matrix (Fin n) (Fin n) ℝ := ![A, B]

/-- `pencilRank` as the 2-slice specialization of `slicesRank`. -/
noncomputable def pencilRank {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  slicesRank (pencil A B)

/-- Slice recombination invariance: a linear recombination of slices
    admits a witness of the same length. -/
lemma isSlicesOfRank_linearComb {k m n r : ℕ} (c : Fin m → Fin k → ℝ)
    {S : Fin k → Matrix (Fin n) (Fin n) ℝ} (h : IsSlicesOfRank r S) :
    IsSlicesOfRank r (fun a => ∑ b, c a b • S b) := by
  obtain ⟨f, u, v, hfuv⟩ := h
  refine ⟨fun s a => ∑ b, c a b * f s b, u, v, fun a => ?_⟩
  calc ∑ b, c a b • S b
      = ∑ b, c a b • ∑ s, (f s b) • vecMulVec (u s) (v s) := by
        simp_rw [fun b => hfuv b]
    _ = ∑ s, (∑ b, c a b * f s b) • vecMulVec (u s) (v s) := by
        simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]

/-- Quaternion coordinates as ℝ⁴; left multiplication as explicit matrix.
    Basis order (1, i, j, k).  Entries are the standard structure table. -/
def Lmat (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q 0, -q 1, -q 2, -q 3;
     q 1,  q 0, -q 3,  q 2;
     q 2,  q 3,  q 0, -q 1;
     q 3, -q 2,  q 1,  q 0]

def qconj (q : Fin 4 → ℝ) : Fin 4 → ℝ := ![q 0, -q 1, -q 2, -q 3]
def qN    (q : Fin 4 → ℝ) : ℝ := q 0^2 + q 1^2 + q 2^2 + q 3^2
def qmul  (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0*q 0 - p 1*q 1 - p 2*q 2 - p 3*q 3,
    p 0*q 1 + p 1*q 0 + p 2*q 3 - p 3*q 2,
    p 0*q 2 - p 1*q 3 + p 2*q 0 + p 3*q 1,
    p 0*q 3 + p 1*q 2 - p 2*q 1 + p 3*q 0]

/-- The τ tensor: slices (1, L_i, L_j). -/
def tau : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 1
  | 1 => Lmat ![0,1,0,0]
  | 2 => Lmat ![0,0,1,0]

end OctoRank
