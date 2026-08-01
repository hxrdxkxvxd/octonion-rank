/- Pencil.lean — the pencil lower bound: if C satisfies C² − 2aC + b = 0
   with a² < b, then pencilRank 1 C ≥ n + n/2.  Stated parametrically in n
   so the quaternion (n = 4) and octonion (n = 8) proofs use it verbatim.

   ========================= PROOF OUTLINE ================================
   A direct kernel-dimension count — no induction, no Kronecker theory,
   and no ℂ-module typeclasses; every step is elementary linear algebra.

   Normalization (uses hdisc, hmin):  c := √(b − a²) > 0,
     J := c⁻¹ • (C − a•1)  satisfies  J * J = −1            [lem: J_sq]
   and a rank-r witness (f,u,v) for the pencil (1, C) yields the two
   decompositions (same u, v, r; α s := f s 0, β s := c⁻¹(f s 1 − a f s 0)):
     1 = ∑ s, α s • u_s v_sᵀ,   J = ∑ s, β s • u_s v_sᵀ.

   CORE LEMMA [key_bound]:  if 1 = ∑ α_s u_s v_sᵀ and J = ∑ β_s u_s v_sᵀ
   with J² = −1 (n×n real, r terms), then n + n/2 ≤ r.  Proof:
   Matrices  U : n×r, U_{is} = u_s i;   A, B : r×n with rows α_s v_s,
   β_s v_s;  D := A + B*J.
   (1) [UA_eq_one, UB_eq_J]  U*A = 1,  U*B = J   (entrywise from the
       decompositions).
   (2) [UD_eq_zero]  U*D = U*A + (U*B)*J = 1 + J² = 0.
   (3) U has a right inverse (A), so mulVecLin U is surjective; rank-
       nullity: finrank(ker U) = r − n, and range(D) ≤ ker(U) by (2), so
       rank D ≤ r − n.
   (4) THE GEOMETRIC HEART [ker_inf_comap_eq_bot]:
       ker D ⊓ (ker D).comap J = ⊥.  For w in both: for every s,
         α_s⟨v_s,w⟩ + β_s⟨v_s,Jw⟩ = 0          (row s of D·w = 0)
         α_s⟨v_s,Jw⟩ − β_s⟨v_s,w⟩ = 0          (row s of D·(Jw) = 0,
                                                 using J²w = −w),
       whence (α_s² + β_s²)·⟨v_s,w⟩ = 0, so α_s⟨v_s,w⟩ = 0 for EVERY s
       (dead terms included: α_s = 0 there).  Then
       w = 1·w = ∑ α_s⟨v_s,w⟩ u_s = 0.
   (5) COUNT.  J is invertible (inverse −J), so finrank((ker D).comap J)
       = finrank(ker D); by finrank_sup_add_finrank_inf and (4):
       2·finrank(ker D) ≤ n, i.e. finrank(ker D) ≤ n/2.  Rank-nullity for
       D: rank D = n − finrank(ker D) ≥ n − n/2 ≥ n/2.  With (3):
       r = n + finrank(ker U) ≥ n + rank D ≥ n + n/2.  ∎
   (`Even n` is not consumed by this route; it is kept in the statement
   for faithfulness to the paper.)

   OUTER ASSEMBLY [pencil_rank_ge]:  pencilRank is an sInf over ℕ; we
   apply `le_csInf`.  Nonemptiness witness [isSlicesOfRank_total]: every
   k-slice family has the crude k·n² decomposition into scaled standard
   basis matrices.  Every member r of the set satisfies the core bound
   via the normalization above.
   ======================================================================= -/
import OctoRank.Defs
import Mathlib.Data.Nat.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

open Matrix Module

namespace OctoRank

/-! ### Nonemptiness: the crude k·n² decomposition -/

/-- Every slice family admits SOME rank-one decomposition (with k·n·n
    terms): scaled standard basis matrices.  Supplies the nonemptiness
    side condition of `le_csInf` in the main theorem. -/
lemma isSlicesOfRank_total {k n : ℕ} (S : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    IsSlicesOfRank (k * (n * n)) S := by
  classical
  let e : Fin k × (Fin n × Fin n) ≃ Fin (k * (n * n)) :=
    (Equiv.prodCongr (Equiv.refl (Fin k)) finProdFinEquiv).trans finProdFinEquiv
  refine ⟨fun s a => if a = (e.symm s).1 then S a (e.symm s).2.1 (e.symm s).2.2 else 0,
          fun s => Pi.single (e.symm s).2.1 1,
          fun s => Pi.single (e.symm s).2.2 1, ?_⟩
  intro a
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Fintype.sum_prod_type]
    ext i' j'
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply,
      Finset.sum_ite_eq, mul_ite, mul_one, mul_zero]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg (fun h => ha' h.symm), zero_smul]

/-! ### The normalized complex structure -/

/-- From the irreducible quadratic: J := c⁻¹ • (C − a•1) squares to −1,
    where c = √(b − a²). -/
lemma J_sq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (hdisc : a^2 < b)
    (hmin : C * C - (2*a) • C + b • (1 : Matrix (Fin n) (Fin n) ℝ) = 0) :
    ((Real.sqrt (b - a^2))⁻¹ • (C - a • 1)) *
      ((Real.sqrt (b - a^2))⁻¹ • (C - a • 1)) = -1 := by
  set c : ℝ := Real.sqrt (b - a^2) with hc
  have hb : 0 < b - a^2 := by nlinarith
  have hc2 : c^2 = b - a^2 := Real.sq_sqrt hb.le
  have hcne : c ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hC2 : C * C = (2*a) • C - b • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h' : C * C - (2*a) • C = -(b • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      eq_neg_of_add_eq_zero_left hmin
    rw [sub_eq_iff_eq_add] at h'
    rw [h', neg_add_eq_sub]
  have expand : (C - a • 1) * (C - a • 1)
      = C * C - (2*a) • C + (a*a) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul]
    module
  have hval : c⁻¹ * c⁻¹ * (a*a - b) = -1 := by
    have hcc : a*a - b = -(c * c) := by nlinarith [hc2]
    have hone : c⁻¹ * c = 1 := inv_mul_cancel₀ hcne
    calc c⁻¹ * c⁻¹ * (a*a - b) = -((c⁻¹ * c) * (c⁻¹ * c)) := by rw [hcc]; ring
      _ = -1 := by rw [hone]; norm_num
  calc (c⁻¹ • (C - a • 1)) * (c⁻¹ • (C - a • 1))
      = (c⁻¹ * c⁻¹) • ((C - a • 1) * (C - a • 1)) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = (c⁻¹ * c⁻¹) • ((a*a - b) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [expand, hC2, sub_smul]
        module
    _ = (c⁻¹ * c⁻¹ * (a*a - b)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [smul_smul]
    _ = -1 := by rw [hval, neg_smul, one_smul]

/-! ### The core lemma (steps 1–5 of the outline) -/

/-- CORE (steps 1–5): two simultaneous rank-one decompositions of 1 and a
    complex structure J force r ≥ n + n/2. -/
lemma key_bound {n r : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J * J = -1)
    (α β : Fin r → ℝ) (u v : Fin r → Fin n → ℝ)
    (h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = ∑ s, α s • vecMulVec (u s) (v s))
    (h2 : J = ∑ s, β s • vecMulVec (u s) (v s)) :
    n + n / 2 ≤ r := by
  classical
  -- (1) the three matrices and the two product identities
  set Um : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i s => u s i with hUm
  set Am : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun s j => α s * v s j with hAm
  set Bm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun s j => β s * v s j with hBm
  have hUA : Um * Am = 1 := by
    ext i j
    conv_rhs => rw [h1]
    simp only [Matrix.mul_apply, hUm, hAm, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hUB : Um * Bm = J := by
    ext i j
    conv_rhs => rw [h2]
    simp only [Matrix.mul_apply, hUm, hBm, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  -- (2) D := A + B*J is killed by U
  set Dm : Matrix (Fin r) (Fin n) ℝ := Am + Bm * J with hDm
  have hUD : Um * Dm = 0 := by
    rw [hDm, Matrix.mul_add, ← Matrix.mul_assoc, hUA, hUB, hJ]
    simp
  -- (3) U is surjective; rank-nullity; rank D ≤ r − n
  have hUsurj : Function.Surjective Um.mulVecLin := by
    intro y
    refine ⟨Am.mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hUA, Matrix.one_mulVec]
  have hkerU : n + finrank ℝ (LinearMap.ker Um.mulVecLin) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker Um.mulVecLin
    rw [LinearMap.range_eq_top.mpr hUsurj, finrank_top] at h
    simpa [Module.finrank_pi] using h
  have hrangeD : LinearMap.range Dm.mulVecLin ≤ LinearMap.ker Um.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hUD]
    ext w i
    simp
  have hDle : finrank ℝ (LinearMap.range Dm.mulVecLin)
      ≤ finrank ℝ (LinearMap.ker Um.mulVecLin) :=
    Submodule.finrank_mono hrangeD
  -- rank-nullity for D
  have hrnD : finrank ℝ (LinearMap.range Dm.mulVecLin)
      + finrank ℝ (LinearMap.ker Dm.mulVecLin) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker Dm.mulVecLin
    simpa [Module.finrank_pi] using h
  set K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker Dm.mulVecLin with hK
  -- row-s formula for D·x
  have hDrow : ∀ (x : Fin n → ℝ) (s : Fin r),
      Dm.mulVec x s = α s * (v s ⬝ᵥ x) + β s * (v s ⬝ᵥ J.mulVec x) := by
    intro x s
    have hA : Am.mulVec x s = α s * (v s ⬝ᵥ x) := by
      simp only [hAm, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hBJ : (Bm * J).mulVec x s = β s * (v s ⬝ᵥ J.mulVec x) := by
      rw [← Matrix.mulVec_mulVec]
      simp only [hBm, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hDm, Matrix.add_mulVec, Pi.add_apply, hA, hBJ]
  -- (4) the geometric heart: K ⊓ J⁻¹K = ⊥
  have hbot : K ⊓ K.comap J.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro w hw
    rw [Submodule.mem_inf] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hw1' : Dm.mulVec w = 0 := hw1
    have hw2' : Dm.mulVec (J.mulVec w) = 0 := hw2
    have hJJ : J.mulVec (J.mulVec w) = -w := by
      rw [Matrix.mulVec_mulVec, hJ, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hrow1 : ∀ s, α s * (v s ⬝ᵥ w) + β s * (v s ⬝ᵥ J.mulVec w) = 0 := by
      intro s
      have := congrFun hw1' s
      rwa [hDrow] at this
    have hrow2 : ∀ s, α s * (v s ⬝ᵥ J.mulVec w) - β s * (v s ⬝ᵥ w) = 0 := by
      intro s
      have := congrFun hw2' s
      rw [hDrow, hJJ] at this
      simpa [dotProduct_neg] using this
    have hzero : ∀ s, α s * (v s ⬝ᵥ w) = 0 := by
      intro s
      rcases eq_or_ne (α s) 0 with h | h
      · rw [h, zero_mul]
      · have hsum : (α s ^ 2 + β s ^ 2) * (v s ⬝ᵥ w) = 0 := by
          linear_combination (α s) * hrow1 s - (β s) * hrow2 s
        have hpos : 0 < α s ^ 2 + β s ^ 2 := by
          have : 0 < α s ^ 2 := by positivity
          nlinarith [sq_nonneg (β s)]
        have := mul_eq_zero.mp hsum
        rcases this with h' | h'
        · exact absurd h' hpos.ne'
        · rw [h', mul_zero]
    -- conclude w = 0 from the identity decomposition
    have : w = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec w := (Matrix.one_mulVec w).symm
    rw [this, h1]
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hz : α s * (∑ j, v s j * w j) = 0 := by
      simpa [dotProduct] using hzero s
    calc ∑ j, α s * (u s i * v s j) * w j
        = ∑ j, u s i * (α s * (v s j * w j)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = u s i * ∑ j, α s * (v s j * w j) := (Finset.mul_sum _ _ _).symm
      _ = u s i * (α s * ∑ j, v s j * w j) := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hz, mul_zero]
  -- (5) the count
  have hJJ' : ∀ w, J.mulVec (J.mulVec w) = -w := by
    intro w
    rw [Matrix.mulVec_mulVec, hJ, Matrix.neg_mulVec, Matrix.one_mulVec]
  let Je : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinear J.mulVecLin (-J.mulVecLin)
      (LinearMap.ext fun w => by simp [hJJ' w])
      (LinearMap.ext fun w => by simp [hJJ' w])
  have hcomapfr : finrank ℝ (K.comap J.mulVecLin) = finrank ℝ K := by
    have hco : K.comap J.mulVecLin = K.map (Je.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
      rw [← Submodule.comap_equiv_eq_map_symm]
      rfl
    rw [hco]
    exact LinearEquiv.finrank_map_eq Je.symm K
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq K (K.comap J.mulVecLin)
  rw [hbot, finrank_bot, add_zero, hcomapfr] at hsup
  have hsuple : finrank ℝ ↥(K ⊔ K.comap J.mulVecLin) ≤ n := by
    have h := Submodule.finrank_le (K ⊔ K.comap J.mulVecLin)
    simpa [Module.finrank_pi] using h
  -- assemble: 2·dim K ≤ n, rank D + dim K = n, rank D ≤ ker U, n + ker U = r
  omega

/-! ### Main theorem -/

/-- E (n-parametric): a pencil (1, C) with C satisfying an irreducible real
    quadratic has pencil rank at least n + n/2. -/
theorem pencil_rank_ge {n : ℕ} (_hn : Even n) (C : Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (hdisc : a^2 < b)
    (hmin : C * C - (2*a) • C + b • (1 : Matrix (Fin n) (Fin n) ℝ) = 0) :
    n + n / 2 ≤ pencilRank 1 C := by
  have hne : {r | IsSlicesOfRank r (pencil 1 C)}.Nonempty :=
    ⟨2 * (n * n), isSlicesOfRank_total _⟩
  refine le_csInf hne ?_
  rintro r ⟨f, u, v, hf⟩
  -- slice equations
  have h0 : (1 : Matrix (Fin n) (Fin n) ℝ) = ∑ s, f s 0 • vecMulVec (u s) (v s) := by
    simpa [pencil] using hf 0
  have h1 : C = ∑ s, f s 1 • vecMulVec (u s) (v s) := by
    simpa [pencil] using hf 1
  -- normalization: J := c⁻¹ • (C − a•1) with its induced decomposition
  set c : ℝ := Real.sqrt (b - a^2) with hc
  have hJdecomp :
      (c⁻¹ • (C - a • 1) : Matrix (Fin n) (Fin n) ℝ)
        = ∑ s, (c⁻¹ * (f s 1 - a * f s 0)) • vecMulVec (u s) (v s) := by
    calc c⁻¹ • (C - a • (1 : Matrix (Fin n) (Fin n) ℝ))
        = c⁻¹ • ((∑ s, f s 1 • vecMulVec (u s) (v s))
            - a • ∑ s, f s 0 • vecMulVec (u s) (v s)) := by rw [← h1, ← h0]
      _ = ∑ s, (c⁻¹ * (f s 1 - a * f s 0)) • vecMulVec (u s) (v s) := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [smul_smul, ← sub_smul, smul_smul]
  exact key_bound _ (J_sq C a b hdisc hmin) _ _ u v h0 hJdecomp

/-- The n = 4 instance used by the quaternion development. -/
theorem pencil_rank_ge_six (C : Matrix (Fin 4) (Fin 4) ℝ) (a b : ℝ)
    (hdisc : a^2 < b)
    (hmin : C * C - (2*a) • C + b • (1 : Matrix (Fin 4) (Fin 4) ℝ) = 0) :
    6 ≤ pencilRank 1 C :=
  pencil_rank_ge (by decide) C a b hdisc hmin

end OctoRank
