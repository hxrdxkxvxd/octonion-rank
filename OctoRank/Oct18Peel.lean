/- Oct18Peel.lean — the k-slice substitution (peeling) lemma
   (Landsberg--Michalek Prop. 3.1, pivot in the last slot) and the
   induction that iterates it. -/
import OctoRank.Defs

open Matrix

namespace OctoRank

/-- General substitution (LM Prop 3.1, k-slice, pivot-last form): if the
    last slice is nonzero, one term can be peeled after correcting the
    other slices by multiples of the pivot. -/
theorem substitution_pivot_last {k n : ℕ}
    (S : Fin (k+1) → Matrix (Fin n) (Fin n) ℝ)
    (hp : S (Fin.last k) ≠ 0) {r : ℕ} (h : IsSlicesOfRank r S) :
    ∃ l : Fin k → ℝ, IsSlicesOfRank (r - 1)
      (fun a : Fin k => S a.castSucc - l a • S (Fin.last k)) := by
  obtain ⟨f, u, v, hfuv⟩ := h
  -- 0 < r is derivable: an empty sum would make the pivot slice 0.
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      exact absurd (by simpa using hfuv (Fin.last k)) hp
    · exact h0
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 :=
    ⟨r - 1, (Nat.succ_pred_eq_of_pos hr).symm⟩
  -- Pivot index: some t with f t (last) ≠ 0 (else the pivot slice is 0).
  have hex : ∃ s, f s (Fin.last k) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp (by rw [hfuv (Fin.last k)]; simp [hc])
  obtain ⟨t, ht⟩ := hex
  refine ⟨fun a => f t a.castSucc / f t (Fin.last k), ?_⟩
  -- Gaussian elimination on the coefficient rows: for any slice index b
  -- and multiplier l killing the pivot term, the corrected slice is a sum
  -- over the r' = r - 1 non-pivot terms.
  have key : ∀ (b : Fin (k+1)) (l : ℝ), l * f t (Fin.last k) = f t b →
      S b - l • S (Fin.last k)
        = ∑ s : Fin r',
            (f (t.succAbove s) b - l * f (t.succAbove s) (Fin.last k)) •
              vecMulVec (u (t.succAbove s)) (v (t.succAbove s)) := by
    intro b l hl
    have expand : S b - l • S (Fin.last k)
        = ∑ s, (f s b - l * f s (Fin.last k)) • vecMulVec (u s) (v s) := by
      rw [hfuv b, hfuv (Fin.last k), Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [smul_smul, ← sub_smul]
    rw [expand,
      Fin.sum_univ_succAbove
        (fun s => (f s b - l * f s (Fin.last k)) • vecMulVec (u s) (v s)) t,
      hl, sub_self, zero_smul, zero_add]
  simp only [Nat.add_sub_cancel]
  refine ⟨fun s a =>
      f (t.succAbove s) a.castSucc
        - (f t a.castSucc / f t (Fin.last k)) * f (t.succAbove s) (Fin.last k),
    fun s => u (t.succAbove s), fun s => v (t.succAbove s), fun a => ?_⟩
  exact key a.castSucc (f t a.castSucc / f t (Fin.last k))
    (div_mul_cancel₀ _ ht)

/-- Monotonicity under peeling for L-families (the induction engine):
    a family of left multiplications by k+1 independent vectors costs at
    least one more than the corrected k-family, which is again an
    L-family of independent vectors.  Stated abstractly for any linear
    matrix assignment Φ with Φ x = 0 ↔ x = 0. -/
theorem slicesRank_L_family_ge {n : ℕ}
    (Φ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hadd : ∀ x y, Φ (x + y) = Φ x + Φ y)
    (hsmul : ∀ (t : ℝ) x, Φ (t • x) = t • Φ x)
    (hzero : ∀ x, Φ x = 0 ↔ x = 0)
    (hpencil : ∀ u v : Fin n → ℝ, LinearIndependent ℝ ![u, v] →
      ∀ {r : ℕ}, IsSlicesOfRank r (pencil (Φ u) (Φ v)) → n + n/2 ≤ r) :
    ∀ (k : ℕ) (w : Fin (k+2) → (Fin n → ℝ)), LinearIndependent ℝ w →
      ∀ {r : ℕ}, IsSlicesOfRank r (fun a => Φ (w a)) →
        n + n/2 + k ≤ r := by
  -- Φ also respects negation and subtraction (hsmul at t = -1).
  have hneg : ∀ y, Φ (-y) = -Φ y := by
    intro y
    have h1 := hsmul (-1) y
    simp only [neg_one_smul] at h1
    exact h1
  have hsub : ∀ x y, Φ (x - y) = Φ x - Φ y := by
    intro x y
    rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]
  intro k
  induction k with
  | zero =>
    -- Base: the 2-family IS the pencil, up to `![w 0, w 1] = w`.
    intro w hw r h
    have h' : IsSlicesOfRank r (pencil (Φ (w 0)) (Φ (w 1))) := by
      have hfam : pencil (Φ (w 0)) (Φ (w 1)) = fun a => Φ (w a) := by
        funext a
        fin_cases a <;> simp [pencil]
      rw [hfam]
      exact h
    have hli : LinearIndependent ℝ ![w 0, w 1] := by
      have hvec : ![w 0, w 1] = w := by
        funext a
        fin_cases a <;> simp
      rw [hvec]
      exact hw
    simpa using hpencil (w 0) (w 1) hli h'
  | succ k ih =>
    intro w hw r h
    -- Pivot slice is nonzero: w last ≠ 0 by independence, then hzero.
    have hwlast : w (Fin.last (k+2)) ≠ 0 := hw.ne_zero _
    have hp : Φ (w (Fin.last (k+2))) ≠ 0 := fun hc =>
      hwlast ((hzero _).mp hc)
    -- Peel one term via the general substitution lemma.
    obtain ⟨l, hpeel⟩ := substitution_pivot_last (fun a => Φ (w a)) hp h
    -- The corrected family is again an L-family (Φ is linear).
    have hpeel' : IsSlicesOfRank (r - 1)
        (fun a : Fin (k+2) =>
          Φ (w a.castSucc - l a • w (Fin.last (k+2)))) := by
      have hfam : (fun a : Fin (k+2) =>
            Φ (w a.castSucc - l a • w (Fin.last (k+2))))
          = fun a : Fin (k+2) =>
              Φ (w a.castSucc) - l a • Φ (w (Fin.last (k+2))) := by
        funext a
        rw [hsub, hsmul]
      rw [hfam]
      exact hpeel
    -- The corrected vectors are again independent: a relation on them
    -- lifts to a relation on the full family w with last coefficient
    -- -(∑ c a * l a).
    have hindep : LinearIndependent ℝ
        (fun a : Fin (k+2) => w a.castSucc - l a • w (Fin.last (k+2))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ a : Fin (k+2),
          (c a • w a.castSucc - (c a * l a) • w (Fin.last (k+2))) = 0 := by
        calc ∑ a : Fin (k+2),
              (c a • w a.castSucc - (c a * l a) • w (Fin.last (k+2)))
            = ∑ a : Fin (k+2),
                c a • (w a.castSucc - l a • w (Fin.last (k+2))) :=
              Finset.sum_congr rfl fun a _ => by rw [smul_sub, smul_smul]
          _ = 0 := hc
      have hrel : ∑ i : Fin (k+2+1),
          (Fin.lastCases (-(∑ a, c a * l a)) c i : ℝ) • w i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [neg_smul, ← sub_eq_add_neg, Finset.sum_smul,
          ← Finset.sum_sub_distrib]
        exact hc'
      have hall := Fintype.linearIndependent_iff.mp hw _ hrel
      intro a
      have h2 := hall a.castSucc
      rwa [Fin.lastCases_castSucc] at h2
    -- Induction hypothesis on the corrected family, then arithmetic.
    have hbound := ih _ hindep hpeel'
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        obtain ⟨f, u, v, hfuv⟩ := h
        exact absurd (by simpa using hfuv (Fin.last (k+2))) hp
      · exact h0
    omega

end OctoRank
