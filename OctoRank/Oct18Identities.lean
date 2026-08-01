/- Oct18Identities.lean — the ℝ-level octonion identities used by the
   lower bound: linearity of Lmat8, the composition identity
   L_x̄ L_x = N(x) I, and its polarization. -/
import OctoRank.Oct18Defs

open Matrix

namespace OctoRank

/-- Lmat8 is ℝ-linear in its argument (needed for peeling and
    polarization). -/
lemma Lmat8_add (x y : Fin 8 → ℝ) : Lmat8 (x + y) = Lmat8 x + Lmat8 y := by
  ext c b
  simp [Lmat8, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma Lmat8_smul (t : ℝ) (x : Fin 8 → ℝ) : Lmat8 (t • x) = t • Lmat8 x := by
  ext c b
  simp only [Lmat8, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Column 0 of Lmat8 x is x itself (e₀ is the unit): forces
    injectivity. -/
lemma Lmat8_col_zero (x : Fin 8 → ℝ) : (fun c => Lmat8 x c 0) = x := by
  have h : ∀ p : Fin 8, Oct18.octoIdx p 0 = p ∧ Oct18.octoSign p 0 = 1 := by
    decide
  funext c
  simp only [Lmat8, Matrix.of_apply, octoTabR]
  calc
    ∑ p, (if Oct18.octoIdx p 0 = c then ((Oct18.octoSign p 0 : ℝ)) else 0) * x p
        = ∑ p, (if p = c then 1 else 0) * x p :=
      Finset.sum_congr rfl fun p _ => by rw [(h p).1, (h p).2]; norm_num
    _ = x c := by simp [ite_mul, Finset.sum_ite_eq']

/-- `e₀` acts as the identity on the left: `Lmat8 (e8R 0) = 1`.  The left-unit
    companion to `Lmat8_col_zero` (which gives the right unit), so that the
    two-sided unit property of `e₀` is a kernel theorem, not only an `#eval`. -/
lemma Lmat8_e0_eq_one : Lmat8 (e8R 0) = 1 := by
  have h : ∀ b : Fin 8, Oct18.octoIdx 0 b = b ∧ Oct18.octoSign 0 b = 1 := by decide
  ext c b
  simp only [Lmat8, Matrix.of_apply, octoTabR, e8R, Matrix.one_apply]
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · rw [(h b).1, (h b).2]
    by_cases hbc : b = c
    · subst hbc; simp
    · simp [hbc, Ne.symm hbc]
  · intro p _ hp
    simp [Ne.symm hp]
  · intro hp
    exact absurd (Finset.mem_univ 0) hp

/-- Lmat8 vanishes only at 0. -/
lemma Lmat8_eq_zero_iff (x : Fin 8 → ℝ) : Lmat8 x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rw [← Lmat8_col_zero x, hx]
    funext c
    simp
  · intro hx
    subst hx
    ext c b
    simp [Lmat8]

set_option maxHeartbeats 1600000 in
/-- W4 as a theorem (composition/inverse property):
    L_x̄ · L_x = N(x) · 1. -/
theorem Lmat8_conj_mul_self (x : Fin 8 → ℝ) :
    Lmat8 (conj8 x) * Lmat8 x = N8 x • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext c b
  fin_cases c <;> fin_cases b <;>
    simp [Lmat8, conj8, N8, octoTabR, Oct18.octoIdx, Oct18.octoSign,
      Matrix.mul_apply, Fin.sum_univ_eight, Matrix.smul_apply] <;> ring

set_option maxHeartbeats 1600000 in
/-- The mirror identity: L_x · L_x̄ = N(x) · 1. -/
theorem Lmat8_mul_conj_self (x : Fin 8 → ℝ) :
    Lmat8 x * Lmat8 (conj8 x) = N8 x • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext c b
  fin_cases c <;> fin_cases b <;>
    simp [Lmat8, conj8, N8, octoTabR, Oct18.octoIdx, Oct18.octoSign,
      Matrix.mul_apply, Fin.sum_univ_eight, Matrix.smul_apply] <;> ring

/-- Conjugation is additive (helper for polarization). -/
private lemma conj8_add (x y : Fin 8 → ℝ) :
    conj8 (x + y) = conj8 x + conj8 y := by
  funext i
  by_cases hi : i = 0
  · simp [conj8, hi]
  · simp only [conj8, Pi.add_apply, if_neg hi]
    ring

/-- Norm of a sum (helper for polarization). -/
private lemma N8_add (x y : Fin 8 → ℝ) :
    N8 (x + y) = N8 x + 2 * inn8 x y + N8 y := by
  simp only [N8, inn8, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- W5 as a theorem (bilinearization; polarization of W4):
    L_x̄·L_y + L_ȳ·L_x = 2⟨x,y⟩·1. -/
theorem Lmat8_polar (x y : Fin 8 → ℝ) :
    Lmat8 (conj8 x) * Lmat8 y + Lmat8 (conj8 y) * Lmat8 x
      = (2 * inn8 x y) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h := Lmat8_conj_mul_self (x + y)
  rw [conj8_add, Lmat8_add, Lmat8_add, add_mul, mul_add, mul_add,
    Lmat8_conj_mul_self x, Lmat8_conj_mul_self y, N8_add, add_smul, add_smul]
    at h
  calc
    Lmat8 (conj8 x) * Lmat8 y + Lmat8 (conj8 y) * Lmat8 x
        = N8 x • (1 : Matrix (Fin 8) (Fin 8) ℝ)
            + Lmat8 (conj8 x) * Lmat8 y
            + (Lmat8 (conj8 y) * Lmat8 x
                + N8 y • (1 : Matrix (Fin 8) (Fin 8) ℝ))
          - N8 x • (1 : Matrix (Fin 8) (Fin 8) ℝ)
          - N8 y • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by abel
    _ = N8 x • (1 : Matrix (Fin 8) (Fin 8) ℝ)
          + (2 * inn8 x y) • (1 : Matrix (Fin 8) (Fin 8) ℝ)
          + N8 y • (1 : Matrix (Fin 8) (Fin 8) ℝ)
          - N8 x • (1 : Matrix (Fin 8) (Fin 8) ℝ)
          - N8 y • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by rw [h]
    _ = (2 * inn8 x y) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by abel

/-- N8 is positive off 0 (helper). -/
private lemma N8_pos {x : Fin 8 → ℝ} (hx : x ≠ 0) : 0 < N8 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  have hterm : 0 < x i ^ 2 := sq_pos_of_ne_zero hi'
  have hle : x i ^ 2 ≤ N8 x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  linarith

/-- L_u is invertible for u ≠ 0 — via the explicit inverse, no
    determinant. -/
theorem Lmat8_isUnit {u : Fin 8 → ℝ} (hu : u ≠ 0) : IsUnit (Lmat8 u) := by
  have hN : N8 u ≠ 0 := ne_of_gt (N8_pos hu)
  refine IsUnit.of_mul_eq_one ((N8 u)⁻¹ • Lmat8 (conj8 u)) ?_
  rw [Matrix.mul_smul, Lmat8_mul_conj_self, smul_smul, inv_mul_cancel₀ hN,
    one_smul]

/-- Norm of t • u + v, expanded (helper for Cauchy–Schwarz). -/
private lemma N8_smul_add (t : ℝ) (u v : Fin 8 → ℝ) :
    N8 (t • u + v) = t ^ 2 * N8 u + 2 * t * inn8 u v + N8 v := by
  simp only [N8, inn8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Strict Cauchy–Schwarz for independent vectors:
    ⟨u,v⟩² < N(u)·N(v). -/
theorem inn8_sq_lt_of_linearIndependent {u v : Fin 8 → ℝ}
    (h : LinearIndependent ℝ ![u, v]) :
    (inn8 u v)^2 < N8 u * N8 v := by
  rw [linearIndependent_fin2] at h
  obtain ⟨hv, hprop⟩ := h
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hv hprop
  -- u ≠ 0 (take a = 0 in hprop)
  have hu : u ≠ 0 := fun h0 => hprop 0 (by simp [h0])
  have hNu : 0 < N8 u := N8_pos hu
  have hNu' : N8 u ≠ 0 := ne_of_gt hNu
  -- for every t, t • u + v ≠ 0, hence its norm is positive
  have hne : ∀ t : ℝ, t • u + v ≠ 0 := by
    intro t h0
    have hv' : v = (-t) • u := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
      exact h0
    by_cases ht : t = 0
    · exact hv (by simpa [ht] using hv')
    · exact hprop (-t)⁻¹ (by
        rw [hv', smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr ht), one_smul])
  -- evaluate the positive quadratic at its vertex
  have hq := N8_pos (hne (-(inn8 u v) / N8 u))
  rw [N8_smul_add] at hq
  have hmul : 0 < N8 u *
      ((-(inn8 u v) / N8 u) ^ 2 * N8 u
        + 2 * (-(inn8 u v) / N8 u) * inn8 u v + N8 v) :=
    mul_pos hNu hq
  have hexp : N8 u *
      ((-(inn8 u v) / N8 u) ^ 2 * N8 u
        + 2 * (-(inn8 u v) / N8 u) * inn8 u v + N8 v)
      = N8 u * N8 v - (inn8 u v) ^ 2 := by
    field_simp
    ring
  rw [hexp] at hmul
  linarith

end OctoRank
