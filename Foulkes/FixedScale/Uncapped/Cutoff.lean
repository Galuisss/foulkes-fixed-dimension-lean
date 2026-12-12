import Foulkes.FixedScale.Uncapped.Extraction
import Foulkes.FixedScale.Uncapped.Majorant

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

variable {σ A : Type*}

private theorem AbsDominated.pow {p q : MvPolynomial σ ℤ} (h : AbsDominated p q) (n : ℕ) :
    AbsDominated (p^n) (q^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact AbsDominated.self (fun _ ↦ by rw [coeff_one]; split <;> norm_num)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem nonneg_completeWeight [Fintype A] (w : A → MvPolynomial σ ℤ)
    (hw : ∀ a e, 0 ≤ (w a).coeff e) (n : ℕ) :
    AbsDominated (completeWeight w n) (completeWeight w n) := by
  rw [completeWeight_eq_sum_piAntidiag]
  apply AbsDominated.sum
  intro f _
  exact AbsDominated.prod _ _ _ (fun a _ ↦ (AbsDominated.self (hw a)).pow (f a))

private theorem shiftedLetter_coeff_nonneg {t B : ℕ} (β : NonemptyAlphabet t B) (e : Fin (t+1) →₀ ℕ) :
    0 ≤ (shiftedLetter β).coeff e := by
  unfold shiftedLetter
  rw [coeff_monomial]
  split <;> norm_num

private theorem shiftedPart_coeff_nonneg {t : ℕ} (β e : Fin (t+1) →₀ ℕ) :
    0 ≤ (shiftedPart β).coeff e := by
  unfold shiftedPart
  rw [coeff_monomial]
  split <;> norm_num

private theorem absDom_geomPrefix {p : MvPolynomial σ ℤ} (h : AbsDominated p p) (N : ℕ) :
    AbsDominated (geomPrefix N p) (geomPrefix N p) :=
  AbsDominated.sum _ _ _ (fun i _ ↦ h.pow i)

private theorem geomPrefix_sub_one_eq {p : MvPolynomial σ ℤ} (N : ℕ) :
    geomPrefix N p-1 = ∑ i ∈ Finset.range N, p^(i+1) := by
  unfold geomPrefix
  rw [Finset.sum_range_succ',pow_zero,add_sub_cancel_right]

def countLoss (t : ℕ) {a : ℕ} (ha : 0 < a) (n N : ℕ) : P (t+1) :=
  ∑ k ∈ Finset.Ico (n+1) (N+1), completeWeight (fun β : NonconstantParts t ha ↦ shiftedLetter β.val) k

theorem shiftedPrefix_sub_eq_countLoss (t : ℕ) {a : ℕ} (ha : 0 < a) {n N : ℕ} (h : n ≤ N) :
    shiftedPrefix t ha N-shiftedPrefix t ha n = countLoss t ha n N := by
  unfold shiftedPrefix completePrefix countLoss
  exact (Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ h)).symm

set_option maxHeartbeats 800000 in
theorem countLoss_nonneg (t : ℕ) {a : ℕ} (ha : 0 < a) (n N : ℕ) :
    AbsDominated (countLoss t ha n N) (countLoss t ha n N) := by
  let w (β : NonconstantParts t ha) : P (t+1) := shiftedLetter β.val
  let f (j : ℕ) := completeWeight w j
  change AbsDominated (∑ k ∈ Finset.Ico (n+1) (N+1), f k) (∑ k ∈ Finset.Ico (n+1) (N+1), f k)
  exact AbsDominated.sum _ f f (fun j _ ↦ nonneg_completeWeight w (fun β ↦ shiftedLetter_coeff_nonneg β.val) j)

def shiftedValue {t : ℕ} (v : Fin (t+1) → ℝ) (m : Fin (t+1) →₀ ℕ) : ℝ :=
  (v 0)^(m.degree-1) * ∏ i : Fin t, (v i.succ)^(m i.succ)

theorem eval_shiftedPart {t : ℕ} (v : Fin (t+1) → ℝ) (m : Fin (t+1) →₀ ℕ) :
    (shiftedPart m).eval₂ (Int.castRingHom ℝ) v = shiftedValue v m := by
  unfold shiftedPart shiftedValue
  rw [eval₂_monomial,map_one,one_mul,Finsupp.prod_pow,Fin.prod_univ_succ]
  simp only [stripExponent_apply,Fin.cons_zero,Fin.cons_succ]

theorem eval_shiftedLetter {t B : ℕ} (v : Fin (t+1) → ℝ) (m : NonemptyAlphabet t B) :
    (shiftedLetter m).eval₂ (Int.castRingHom ℝ) v = shiftedValue v (nonemptyAlphabetEquiv m).val := by
  rw [← shiftedPart_eq_shiftedLetter,eval_shiftedPart]

theorem shiftedValue_nonneg {t : ℕ} {v : Fin (t+1) → ℝ} (hv : ∀ i, 0 ≤ v i)
    (m : Fin (t+1) →₀ ℕ) : 0 ≤ shiftedValue v m := by
  unfold shiftedValue
  exact mul_nonneg (pow_nonneg (hv 0) _) (Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hv i.succ) _))

/-- Raising the count variable bounds the omitted count terms of the
actual shifted polynomial. -/
theorem countLoss_eval_le (t : ℕ) {a : ℕ} (ha : 0 < a) {n N : ℕ}
    {v : Fin (t+1) → ℝ} (hv : ∀ i, 0 ≤ v i) {z : ℝ} (hz : 1 ≤ z)
    (hconv : ∀ m : NonconstantIndex t a, z*shiftedValue v m.val.val < 1) :
    (countLoss t ha n N).eval₂ (Int.castRingHom ℝ) v ≤
      ((N-n : ℕ) : ℝ)/z^(n+1)*
        ∏ m : NonconstantIndex t a, (1-z*shiftedValue v m.val.val)⁻¹ := by
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v
  let w (m : NonconstantIndex t a) := shiftedValue v m.val.val
  let E := ∏ m : NonconstantIndex t a, (1-z*w m)⁻¹
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hE : 0 ≤ E := Finset.prod_nonneg (fun m _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (hconv m).le))
  change ev (countLoss t ha n N) ≤ _
  unfold countLoss
  rw [map_sum]
  calc
    _ ≤ ∑ _k ∈ Finset.Ico (n+1) (N+1), E/z^(n+1) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [completeWeight_map]
      have he (β : NonconstantParts t ha) :
          ev (shiftedLetter β.val) = w (nonconstantAlphabetEquiv ha β) := eval_shiftedLetter v β.val
      simp_rw [he]
      rw [completeWeight_equiv (nonconstantAlphabetEquiv ha)]
      have hw (m : NonconstantIndex t a) : 0 ≤ w m := shiftedValue_nonneg hv m.val.val
      have hcw := completeWeight_mul_pow_le_prod (y := w) hz'.le hw hconv k
      have hk' := (Finset.mem_Ico.mp hk).1
      calc
        _ ≤ E/z^k := (le_div_iff₀ (pow_pos hz' _)).2 (by simpa only [mul_comm (z^k)] using hcw)
        _ ≤ _ := div_le_div_of_nonneg_left hE (pow_pos hz' _) (pow_le_pow_right₀ hz hk')
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,show N+1-(n+1) = N-n by omega]
      unfold E w
      ring

abbrev OversizedParts (t a B : ℕ) := {m : NonconstantIndex t B // a < m.val.val.degree}

def oversizedGeom (t a B N : ℕ) : P (t+1) :=
  ∏ m : OversizedParts t a B, geomPrefix N (shiftedPart m.val.val.val)

def sizeLoss (t : ℕ) {a : ℕ} (ha : 0 < a) (B N : ℕ) : P (t+1) :=
  shiftedGeom t ha N*(oversizedGeom t a B N-1)

private theorem shiftedGeom_eq_index (t : ℕ) {a : ℕ} (ha : 0 < a) (N : ℕ) :
    shiftedGeom t ha N = ∏ m : NonconstantIndex t a, geomPrefix N (shiftedPart m.val.val) := by
  unfold shiftedGeom
  exact Fintype.prod_equiv (nonconstantAlphabetEquiv ha) _ _ (fun m ↦ congrArg (geomPrefix N)
    (shiftedPart_eq_shiftedLetter m.val).symm)

theorem shiftedGeom_eq_mul_oversized (t : ℕ) {a B : ℕ} (ha : 0 < a) (hB : 0 < B)
    (hab : a ≤ B) (N : ℕ) :
    shiftedGeom t hB N = shiftedGeom t ha N*oversizedGeom t a B N := by
  rw [shiftedGeom_eq_index t hB,shiftedGeom_eq_index t ha]
  let pred (m : NonconstantIndex t B) := m.val.val.degree ≤ a
  let e : {m : NonconstantIndex t B // pred m} ≃ NonconstantIndex t a :=
    { toFun := fun m ↦ ⟨⟨m.val.val.val,m.val.val.property.1,m.property⟩,m.val.property⟩
      invFun := fun m ↦ ⟨⟨⟨m.val.val,m.val.property.1,m.val.property.2.trans hab⟩,m.property⟩,m.val.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h := Fintype.prod_subtype_mul_prod_subtype pred
    (fun m ↦ geomPrefix N (shiftedPart m.val.val))
  have hf : (∏ m : {m : NonconstantIndex t B // pred m}, geomPrefix N (shiftedPart m.val.val.val)) =
      ∏ m : NonconstantIndex t a, geomPrefix N (shiftedPart m.val.val) :=
    Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
  rw [← h,hf]
  unfold oversizedGeom
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun _ ↦ not_le)) _ _ (fun _ ↦ rfl)

theorem shiftedGeom_sub_eq_sizeLoss (t : ℕ) {a B : ℕ} (ha : 0 < a) (hB : 0 < B)
    (hab : a ≤ B) (N : ℕ) :
    shiftedGeom t hB N-shiftedGeom t ha N = sizeLoss t ha B N := by
  rw [shiftedGeom_eq_mul_oversized t ha hB hab]
  unfold sizeLoss
  ring

private theorem geom_prod_sub_one_nonneg {A : Type*} (s : Finset A) (f : A → MvPolynomial σ ℤ)
    (h : ∀ a ∈ s, AbsDominated (f a) (f a)) (N : ℕ) :
    AbsDominated ((∏ a ∈ s, geomPrefix N (f a))-1) ((∏ a ∈ s, geomPrefix N (f a))-1) := by
  induction s using Finset.induction with
  | empty =>
    simp only [prod_empty,sub_self]
    exact AbsDominated.self (fun _ ↦ le_rfl)
  | insert a s ha ih =>
    have h₀ := h a (mem_insert_self _ _)
    have h₁ := ih (fun i hi ↦ h i (mem_insert_of_mem hi))
    have hRest := AbsDominated.prod s _ _ (fun i hi ↦ absDom_geomPrefix (h i (mem_insert_of_mem hi)) N)
    have h₂ : AbsDominated (geomPrefix N (f a)-1) (geomPrefix N (f a)-1) := by
      rw [geomPrefix_sub_one_eq]
      exact AbsDominated.sum _ _ _ (fun k _ ↦ h₀.pow (k+1))
    rw [prod_insert ha,show geomPrefix N (f a)*(∏ i ∈ s, geomPrefix N (f i))-1 =
      (geomPrefix N (f a)-1)*(∏ i ∈ s, geomPrefix N (f i))+((∏ i ∈ s, geomPrefix N (f i))-1) by ring]
    exact (h₂.mul hRest).add h₁

set_option maxHeartbeats 800000 in
theorem sizeLoss_nonneg (t : ℕ) {a : ℕ} (ha : 0 < a) (B N : ℕ) :
    AbsDominated (sizeLoss t ha B N) (sizeLoss t ha B N) := by
  unfold sizeLoss oversizedGeom
  rw [shiftedGeom_eq_index]
  let f (i : NonconstantIndex t a) := geomPrefix N (shiftedPart i.val.val)
  let g (i : OversizedParts t a B) := shiftedPart i.val.val.val
  have hCap := AbsDominated.prod Finset.univ f f (fun i _ ↦
    absDom_geomPrefix (AbsDominated.self (shiftedPart_coeff_nonneg i.val.val)) N)
  have hBig := geom_prod_sub_one_nonneg Finset.univ g
    (fun i _ ↦ AbsDominated.self (shiftedPart_coeff_nonneg i.val.val.val)) N
  exact hCap.mul hBig

private def geomSum (N : ℕ) (w : ℝ) : ℝ := ∑ k ∈ Finset.range (N+1), w^k

private theorem geomSum_ge_one (N : ℕ) {w : ℝ} (hw : 0 ≤ w) : 1 ≤ geomSum N w := by
  unfold geomSum
  rw [Finset.sum_range_succ',pow_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ ↦ pow_nonneg hw _))

private theorem geomSum_sub_one_le (N : ℕ) {w : ℝ} (hw : 0 ≤ w) : geomSum N w-1 ≤ w*geomSum N w := by
  unfold geomSum
  conv_lhs => rw [Finset.sum_range_succ',pow_zero,add_sub_cancel_right]
  rw [Finset.mul_sum]
  simp_rw [pow_succ' w]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _)) (fun j _ _ ↦ mul_nonneg hw (pow_nonneg hw _))

private theorem geomSum_le_inv (N : ℕ) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w < 1) :
    geomSum N w ≤ (1-w)⁻¹ := by
  unfold geomSum
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hw₁)).2
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hw _)

private theorem eval_geomPrefix (N : ℕ) (v : σ → ℝ) (p : MvPolynomial σ ℤ) :
    (geomPrefix N p).eval₂ (Int.castRingHom ℝ) v = geomSum N (p.eval₂ (Int.castRingHom ℝ) v) := by
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v
  change ev (geomPrefix N p) = geomSum N (ev p)
  simp [geomPrefix,geomSum]

private theorem geom_prod_sub_one_eval (s : Finset A) (w : A → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (N : ℕ) :
    (∏ j ∈ s, geomSum N (w j))-1 ≤ (∏ j ∈ s, geomSum N (w j))*(∑ j ∈ s, w j) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    let g := geomSum N (w a)
    let G := ∏ j ∈ s, geomSum N (w j)
    let W := ∑ j ∈ s, w j
    have hwa := hw a (mem_insert_self _ _)
    have hwr (j : A) (hj : j ∈ s) := hw j (mem_insert_of_mem hj)
    have hg : 1 ≤ g := geomSum_ge_one N hwa
    have hG : 0 ≤ G := Finset.prod_nonneg (fun j hj ↦ zero_le_one.trans (geomSum_ge_one N (hwr j hj)))
    have hW : 0 ≤ W := Finset.sum_nonneg hwr
    rw [prod_insert ha,sum_insert ha]
    change g*G-1 ≤ g*G*(w a+W)
    calc
      _ = (g-1)*G+(G-1) := by ring
      _ ≤ (w a*g)*G+G*W := add_le_add (mul_le_mul_of_nonneg_right (geomSum_sub_one_le N hwa) hG) (ih hwr)
      _ ≤ (w a*g)*G+(g*G)*W := by
        have hh : G ≤ g*G := le_mul_of_one_le_left hG hg
        exact add_le_add_right (mul_le_mul_of_nonneg_right hh hW) _
      _ = _ := by ring

/-- The omitted oversized atoms cost the unperturbed normalizer
times the sum of their actual shifted weights. -/
theorem sizeLoss_eval_le (t : ℕ) {a B : ℕ} (ha : 0 < a) (hB : 0 < B) (hab : a ≤ B) (N : ℕ)
    {v : Fin (t+1) → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hconv : ∀ m : NonconstantIndex t B, shiftedValue v m.val.val < 1) :
    (sizeLoss t ha B N).eval₂ (Int.castRingHom ℝ) v ≤
      (∏ m : NonconstantIndex t B, (1-shiftedValue v m.val.val)⁻¹) *
        ∑ m : OversizedParts t a B, shiftedValue v m.val.val.val := by
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v
  let w (m : OversizedParts t a B) := shiftedValue v m.val.val.val
  let P₀ := ev (shiftedGeom t ha N)
  let P₁ := ev (oversizedGeom t a B N)
  have hP₀ : 0 ≤ P₀ := by
    unfold P₀
    rw [shiftedGeom_eq_index,map_prod]
    apply Finset.prod_nonneg
    intro m _
    change 0 ≤ (geomPrefix N (shiftedPart m.val.val)).eval₂ _ _
    rw [eval_geomPrefix,eval_shiftedPart]
    exact zero_le_one.trans (geomSum_ge_one N (shiftedValue_nonneg hv _))
  have hP₁ : P₁ = ∏ m : OversizedParts t a B, geomSum N (w m) := by
    unfold P₁ oversizedGeom
    rw [map_prod]
    exact Finset.prod_congr rfl (fun m _ ↦ (eval_geomPrefix N v _).trans
      (congrArg (geomSum N) (eval_shiftedPart v m.val.val.val)))
  have hP : P₀*P₁ ≤ ∏ m : NonconstantIndex t B, (1-shiftedValue v m.val.val)⁻¹ := by
    unfold P₀ P₁
    rw [← map_mul,← shiftedGeom_eq_mul_oversized t ha hB hab,shiftedGeom_eq_index,map_prod]
    apply Finset.prod_le_prod₀
    · intro m _
      change 0 ≤ (geomPrefix N (shiftedPart m.val.val)).eval₂ _ _
      rw [eval_geomPrefix,eval_shiftedPart]
      exact zero_le_one.trans (geomSum_ge_one N (shiftedValue_nonneg hv _))
    · intro m _
      change (geomPrefix N (shiftedPart m.val.val)).eval₂ _ _ ≤ _
      rw [eval_geomPrefix,eval_shiftedPart]
      exact geomSum_le_inv N (shiftedValue_nonneg hv _) (hconv m)
  change ev (sizeLoss t ha B N) ≤ _
  unfold sizeLoss
  rw [map_mul,map_sub,map_one]
  change P₀*(P₁-1) ≤ _
  calc
    _ ≤ P₀*(P₁*∑ m, w m) := by
      have h := geom_prod_sub_one_eval Finset.univ w (fun m _ ↦ shiftedValue_nonneg hv m.val.val.val) N
      exact mul_le_mul_of_nonneg_left (by simpa only [hP₁] using h) hP₀
    _ = (P₀*P₁)*∑ m, w m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (Finset.sum_nonneg (fun m _ ↦ shiftedValue_nonneg hv m.val.val.val))

end
end Foulkes.FixedScale.Uncapped
