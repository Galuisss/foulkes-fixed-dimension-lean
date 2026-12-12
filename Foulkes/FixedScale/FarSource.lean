import Foulkes.FixedComparison
import Foulkes.FixedScale.FarSequences
import Foulkes.FixedScale.DiscretePressure

open Filter
open Foulkes.Finite
open scoped BigOperators

namespace Foulkes.FixedScale

/-- The sum over any finite set of exponent vectors is dominated by the
product of geometric sums in its coordinates. -/
theorem geometric_weight_sum_le {ι : Type*} [Fintype ι] (S : Finset (ι → ℕ)) {D : ℕ}
    {y : ι → ℝ} (hD : ∀ f ∈ S, ∀ i, f i ≤ D)
    (hy : ∀ i, 0 ≤ y i) (h₁ : ∀ i, y i < 1) :
    (∑ f ∈ S, ∏ i, y i ^ f i) ≤ ∏ i, (1 - y i)⁻¹ := by
  classical
  have hs : S ⊆ Fintype.piFinset (fun _ : ι ↦ Finset.range (D + 1)) := by
    intro f hf
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hD f hf i))
  calc
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range (D + 1)), ∏ i, y i ^ f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun f _ _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hy i) _
    _ = ∏ i, ∑ j ∈ Finset.range (D + 1), y i ^ j := Finset.sum_prod_piFinset _ _
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg (hy i) _)
      intro i _
      rw [← tsum_geometric_of_lt_one (hy i) (h₁ i)]
      exact (summable_geometric_of_lt_one (hy i) (h₁ i)).sum_le_tsum _ fun _ _ ↦ pow_nonneg (hy i) _

theorem completeWeight_mul_pow_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) (hy : ∀ i, 0 ≤ y i) (h₁ : ∀ i, t * y i < 1) (d : ℕ) :
    t^d * completeWeight y d ≤ ∏ i, (1 - t * y i)⁻¹ := by
  rw [completeWeight_eq_sum_piAntidiag, Finset.mul_sum]
  refine le_trans ?_ (geometric_weight_sum_le (D := d) (y := fun i ↦ t * y i)
    (Finset.piAntidiag Finset.univ d) ?_ (fun i ↦ mul_nonneg ht (hy i)) h₁)
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro f hf
    have hf' := (Finset.mem_piAntidiag.mp hf).1
    rw [← hf', ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    simp_rw [mul_pow]
  · intro f hf i
    have hf' := (Finset.mem_piAntidiag.mp hf).1
    rw [← hf']
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (f j)) (Finset.mem_univ i)

theorem neg_log_one_sub_le_two_mul {z : ℝ} (hz : 0 ≤ z) (hhalf : z ≤ 1 / 2) :
    -Real.log (1 - z) ≤ 2 * z := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - z))
  rw [Real.log_inv] at h
  refine h.trans ?_
  rw [← one_div]
  have he : 1 / (1 - z) - 1 = z / (1 - z) := by
    field_simp [show 1 - z ≠ 0 by linarith]
    ring
  rw [he]
  exact (div_le_iff₀ (by linarith : 0 < 1 - z)).2 (by nlinarith [mul_nonneg hz (show 0 ≤ 1 - 2*z by linarith)])

theorem inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have h₀ := Real.add_one_le_exp x
  have h₁ : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg, ← one_div, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  have h₂ : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have h₃ : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
    rw [h₃]
    exact sub_le_sub_left h₁ 1
  rw [← one_div]
  exact (div_le_div_of_nonneg_left zero_le_one (div_pos hx (by linarith)) h₂).trans_eq (by field_simp; ring)


private theorem coeff_plethysmWeight_nonneg (r d n : ℕ) (l : Fin r →₀ ℕ) :
    0 ≤ (plethysmWeight r d n).coeff l := by
  classical
  have hmul {p q : MvPolynomial (Fin r) ℤ}
      (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) :
      ∀ m, 0 ≤ (p * q).coeff m := by
    intro m
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i.1) (hq i.2)
  have hone (m : Fin r →₀ ℕ) : 0 ≤ (1 : MvPolynomial (Fin r) ℤ).coeff m := by
    simp only [MvPolynomial.coeff_one]
    split <;> norm_num
  have hpow (α : InnerWeights r d) (j : ℕ) (m : Fin r →₀ ℕ) :
      0 ≤ (innerWeight r d α ^ j).coeff m := by
    rw [innerWeight, MvPolynomial.monomial_pow, MvPolynomial.coeff_monomial]
    split <;> simp
  have hprod (u : InnerWeights r d → ℕ) (T : Finset (InnerWeights r d)) :
      ∀ m : Fin r →₀ ℕ, 0 ≤ (∏ α ∈ T, innerWeight r d α ^ u α).coeff m := by
    induction T using Finset.induction_on with
    | empty => simpa using hone
    | insert a T ha ht =>
      rw [Finset.prod_insert ha]
      exact hmul (hpow a (u a)) ht
  unfold plethysmWeight
  rw [completeWeight_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun u _ ↦ hprod u Finset.univ l

private theorem coeff_cast_mul_monomial_le_eval {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℤ) (hp : ∀ m, 0 ≤ p.coeff m) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (k : ι →₀ ℕ) :
    (p.coeff k : ℝ) * (∏ i, x i ^ k i) ≤ p.eval₂ (Int.castRingHom ℝ) x := by
  classical
  rw [MvPolynomial.eval₂_eq']
  change _ ≤ ∑ d ∈ p.support, (p.coeff d : ℝ) * ∏ i, x i ^ d i
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum
      (f := fun d ↦ (p.coeff d : ℝ) * ∏ i, x i ^ d i)
      (fun d _ ↦ mul_nonneg (by exact_mod_cast hp d) (Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hx i) _))) hk
  · have he : p.coeff k = 0 := by simpa [MvPolynomial.mem_support_iff] using hk
    rw [he, Int.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun d _ ↦
      mul_nonneg (by exact_mod_cast hp d) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)

theorem sourceMultiplicity_mul_weight_le_eval {r : ℕ} (z : Configuration r)
    {x : Fin (r+3) → ℝ} (hx₀ : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i ≤ 1) :
    z.sourceMultiplicity * (∏ i, x i ^ (z.rows i + weightStaircase (r+3) i)) ≤
      ((r+3).factorial : ℝ) * (plethysmWeight (r+3) z.b z.a).eval₂ (Int.castRingHom ℝ) x := by
  classical
  let p := plethysmWeight (r+3) z.b z.a
  let L := stripExponent (fun i ↦ z.rows i + weightStaircase (r+3) i)
  let D (σ : Equiv.Perm (Fin (r+3))) := stripExponent (fun i ↦ weightStaircase (r+3) (σ i))
  let X := ∏ i, x i ^ L i
  let E := p.eval₂ (Int.castRingHom ℝ) x
  have hcoeff (m : Fin (r+3) →₀ ℕ) : 0 ≤ (p.coeff m : ℝ) := by
    exact_mod_cast coeff_plethysmWeight_nonneg (r+3) z.b z.a m
  have hEval : 0 ≤ E := (mul_nonneg (hcoeff 0) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx₀ i) _)).trans
    (coeff_cast_mul_monomial_le_eval p (coeff_plethysmWeight_nonneg (r+3) z.b z.a) hx₀ 0)
  have hX : 0 ≤ X := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx₀ i) _
  let coeffTerm (σ : Equiv.Perm (Fin (r+3))) : ℤ :=
    if D σ ≤ L then p.coeff (L - D σ) * (Equiv.Perm.sign σ : ℤ) else 0
  have hcoeffSum : z.sourceMultiplicity = ∑ σ, (coeffTerm σ : ℝ) := by
    unfold Configuration.sourceMultiplicity OAI.Problem346.FiniteCharacter.schurMultiplicity alternantCoefficient stripAlternant
    rw [Finset.mul_sum, MvPolynomial.coeff_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [MvPolynomial.coeff_mul_monomial']
  have hbound (σ : Equiv.Perm (Fin (r+3))) : (coeffTerm σ : ℝ) * X ≤ E := by
    by_cases h : D σ ≤ L
    · have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≤ 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      have hX' : X ≤ ∏ i, x i ^ (L - D σ) i := by
        apply Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx₀ i) _)
        intro i _
        exact pow_le_pow_of_le_one (hx₀ i) (hx₁ i)
          (by rw [Finsupp.tsub_apply]; exact Nat.sub_le _ _)
      simp only [coeffTerm, h, ite_true, Int.cast_mul]
      calc
        _ ≤ (p.coeff (L - D σ) : ℝ) * X := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsign (hcoeff (L - D σ))) hX
        _ ≤ (p.coeff (L - D σ) : ℝ) * (∏ i, x i ^ (L - D σ) i) :=
          mul_le_mul_of_nonneg_left hX' (hcoeff _)
        _ ≤ E := coeff_cast_mul_monomial_le_eval p (coeff_plethysmWeight_nonneg (r+3) z.b z.a) hx₀ _
    · simpa [coeffTerm, h] using hEval
  have hXcomp : X = ∏ i, x i ^ (z.rows i + weightStaircase (r+3) i) := by
    simp [X, L]
  rw [← hXcomp, hcoeffSum, Finset.sum_mul]
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin (r+3)), E := Finset.sum_le_sum fun σ _ ↦ hbound σ
    _ = _ := by simp [Fintype.card_perm, E, p]


noncomputable def innerRealWeight {n d : ℕ} (x : Fin n → ℝ) (α : InnerWeights n d) : ℝ :=
  ∏ i, x i ^ α.val i

theorem eval_plethysmWeight_eq_completeWeight {n d j : ℕ} (x : Fin n → ℝ) :
    (plethysmWeight n d j).eval₂ (Int.castRingHom ℝ) x = completeWeight (innerRealWeight (d := d) x) j := by
  unfold plethysmWeight
  change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x (completeWeight (innerWeight n d) j) = _
  rw [completeWeight_map]
  congr 1
  funext α
  change (innerWeight n d α).eval₂ (Int.castRingHom ℝ) x = innerRealWeight x α
  rw [innerWeight, MvPolynomial.eval₂_monomial, map_one, one_mul, Finsupp.prod_pow]
  simp [innerRealWeight]

theorem sum_innerRealWeight_le_tail_product {n d : ℕ} {x : Fin (n+1) → ℝ}
    (hx₁ : x 0 = 1) (hx₀ : ∀ i : Fin n, 0 ≤ x i.succ) (hx : ∀ i : Fin n, x i.succ < 1) :
    (∑ α : InnerWeights (n+1) d, innerRealWeight x α) ≤ ∏ i : Fin n, (1 - x i.succ)⁻¹ := by
  classical
  let T := Finset.piAntidiag (Finset.univ : Finset (Fin (n+1))) d
  let tail (α : Fin (n+1) → ℕ) : Fin n → ℕ := fun i ↦ α i.succ
  have hi : Set.InjOn tail ↑T := by
    intro α hα β hβ he
    have hα' := (Finset.mem_piAntidiag.mp hα).1
    have hβ' := (Finset.mem_piAntidiag.mp hβ).1
    rw [Fin.sum_univ_succ] at hα' hβ'
    change (fun i : Fin n ↦ α i.succ) = (fun i : Fin n ↦ β i.succ) at he
    rw [he] at hα'
    funext i
    cases i using Fin.cases with
    | zero => omega
    | succ i => exact congrFun he i
  calc
    _ = ∑ α ∈ T, ∏ i : Fin (n+1), x i ^ α i := Finset.sum_coe_sort _ _
    _ = ∑ f ∈ T.image tail, ∏ i : Fin n, x i.succ ^ f i := by
      rw [Finset.sum_image hi]
      apply Finset.sum_congr rfl
      intro α _
      simp [Fin.prod_univ_succ, hx₁, tail]
    _ ≤ _ := geometric_weight_sum_le (D := d) _ (fun f hf i ↦ by
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hf
      have hα' := (Finset.mem_piAntidiag.mp hα).1
      exact (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i)) (Finset.mem_univ i.succ)).trans_eq hα')
      hx₀ hx

theorem log_inner_euler_product_le {n d : ℕ} {x : Fin (n+1) → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (ht₂ : t ≤ 1 / 2) (hx₁ : x 0 = 1)
    (hx₀ : ∀ i : Fin n, 0 ≤ x i.succ) (hx : ∀ i : Fin n, x i.succ < 1) :
    Real.log (∏ α : InnerWeights (n+1) d, (1 - t * innerRealWeight x α)⁻¹) ≤
      (2 * t) * ∏ i : Fin n, (1 - x i.succ)⁻¹ := by
  have hxpos (i : Fin (n+1)) : 0 ≤ x i := i.cases (by rw [hx₁]; norm_num) hx₀
  have hxle (i : Fin (n+1)) : x i ≤ 1 := i.cases (by rw [hx₁]) (fun i ↦ (hx i).le)
  have hpos (α : InnerWeights (n+1) d) : 0 ≤ innerRealWeight x α :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (hxpos i) _
  have hle (α : InnerWeights (n+1) d) : t * innerRealWeight x α ≤ 1 / 2 := by
    have h : innerRealWeight x α ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hxpos i) _) (fun i _ ↦ pow_le_one₀ (hxpos i) (hxle i))
    exact (mul_le_of_le_one_right ht h).trans ht₂
  rw [Real.log_prod fun α _ ↦ inv_ne_zero (show 1 - t * innerRealWeight x α ≠ 0 by linarith [hle α])]
  simp_rw [Real.log_inv]
  calc
    _ ≤ ∑ α : InnerWeights (n+1) d, 2 * (t * innerRealWeight x α) := Finset.sum_le_sum fun α _ ↦
      neg_log_one_sub_le_two_mul (mul_nonneg ht (hpos α)) (hle α)
    _ = (2 * t) * ∑ α : InnerWeights (n+1) d, innerRealWeight x α := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_innerRealWeight_le_tail_product hx₁ hx₀ hx) (by positivity)


noncomputable def tailLength {r : ℕ} (z : Configuration r) (i : Fin (r+2)) : ℝ :=
  1 + (z.rows i.succ : ℝ) / z.a

theorem tailLength_ge_one {r : ℕ} (z : Configuration r) (i : Fin (r+2)) :
    1 ≤ tailLength z i := le_add_of_nonneg_right (by positivity)

theorem tailLength_pos {r : ℕ} (z : Configuration r) (i : Fin (r+2)) :
    0 < tailLength z i := zero_lt_one.trans_le (tailLength_ge_one z i)

noncomputable def farEvaluationPoint {r : ℕ} (z : Configuration r) : Fin (r+3) → ℝ :=
  Fin.cons 1 (fun i ↦ Real.exp (-(tailLength z i)⁻¹))

theorem farEvaluationPoint_pos {r : ℕ} (z : Configuration r) (i : Fin (r+3)) :
    0 < farEvaluationPoint z i := by
  cases i using Fin.cases with
  | zero => exact zero_lt_one
  | succ i => exact Real.exp_pos _

theorem farEvaluationPoint_succ_lt {r : ℕ} (z : Configuration r) (i : Fin (r+2)) :
    farEvaluationPoint z i.succ < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr (tailLength_pos z i)))

theorem farEvaluation_tail_product_le {r : ℕ} (z : Configuration r) :
    (∏ i : Fin (r+2), (1 - farEvaluationPoint z i.succ)⁻¹) ≤ (2 : ℝ)^(r+2) * z.box := by
  have h (i : Fin (r+2)) : (1 - farEvaluationPoint z i.succ)⁻¹ ≤ 2 * tailLength z i := by
    have h₀ := inv_one_sub_exp_neg_le (inv_pos.mpr (tailLength_pos z i))
    change (1 - Real.exp (-(tailLength z i)⁻¹))⁻¹ ≤ _
    rw [inv_inv] at h₀
    exact h₀.trans (by linarith [tailLength_ge_one z i])
  calc
    _ ≤ ∏ i : Fin (r+2), 2 * tailLength z i := Finset.prod_le_prod₀
      (fun i _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (farEvaluationPoint_succ_lt z i).le))
      (fun i _ ↦ h i)
    _ = _ := by simp [Finset.prod_mul_distrib, tailLength, Configuration.box]

theorem farEvaluation_shifted_log_lower {r : ℕ} (z : Configuration r) :
    -(((r : ℝ) + 2) * ((z.a : ℝ) + ((r : ℝ) + 3))) ≤
      Real.log (∏ i, farEvaluationPoint z i ^ (z.rows i + weightStaircase (r+3) i)) := by
  rw [Real.log_prod fun i _ ↦ pow_ne_zero _ (farEvaluationPoint_pos z i).ne']
  simp_rw [Real.log_pow]
  rw [Fin.sum_univ_succ]
  have hx0 : farEvaluationPoint z 0 = 1 := rfl
  rw [hx0, Real.log_one, mul_zero, zero_add]
  have hlower (i : Fin (r+2)) :
      -((z.a : ℝ) + ((r : ℝ) + 3)) ≤
        (z.rows i.succ + weightStaircase (r+3) i.succ : ℕ) *
          Real.log (farEvaluationPoint z i.succ) := by
    change -((z.a : ℝ) + ((r : ℝ) + 3)) ≤
      (↑(z.rows i.succ + weightStaircase (r+3) i.succ) : ℝ) *
        Real.log (Real.exp (-(tailLength z i)⁻¹))
    rw [Real.log_exp, Nat.cast_add, mul_neg, ← div_eq_mul_inv, div_eq_mul_inv, add_mul]
    have hm : (z.rows i.succ : ℝ) / tailLength z i ≤ z.a := by
      apply (div_le_iff₀ (tailLength_pos z i)).2
      unfold tailLength
      rw [mul_add, mul_one, ← mul_div_assoc]
      field_simp [z.a_pos.ne']
      nlinarith only [sq_nonneg (z.a : ℝ)]
    have hδ : (weightStaircase (r+3) i.succ : ℝ) ≤ (r : ℝ) + 3 := by
      exact_mod_cast (show weightStaircase (r+3) i.succ ≤ r+3 by
        unfold weightStaircase
        omega)
    have hr : (weightStaircase (r+3) i.succ : ℝ) / tailLength z i ≤ (r : ℝ) + 3 :=
      (div_le_self (Nat.cast_nonneg _) (tailLength_ge_one z i)).trans hδ
    simp only [div_eq_mul_inv] at hm hr
    linarith only [hm, hr]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (r+2)))) (fun i _ ↦ hlower i)
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_add, Nat.cast_ofNat, mul_neg] using hs

theorem sourceMultiplicity_log_upper {r : ℕ} (z : Configuration r)
    (hW : 2 ≤ z.box / z.a) (hF : 0 < z.sourceMultiplicity) :
    Real.log z.sourceMultiplicity ≤ (z.a : ℝ) * Real.log (z.box / z.a) +
      ((2 : ℝ) * 2^(r+2) + ((r : ℝ)+2) * ((r : ℝ)+4) +
        Real.log ((r+3).factorial : ℝ)) * z.a := by
  let x := farEvaluationPoint z
  let W := z.box / z.a
  let t := W⁻¹
  let d := r + 3
  let R := ∏ i, x i ^ (z.rows i + weightStaircase d i)
  let E := ∏ α : InnerWeights d z.b, (1 - t * innerRealWeight x α)⁻¹
  have hW₀ : 0 < W := zero_lt_two.trans_le hW
  have ht : 0 < t := inv_pos.mpr hW₀
  have ht₂ : t ≤ 1 / 2 := by
    change W⁻¹ ≤ 1 / 2
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hW
  have hx₀ (i : Fin d) : 0 < x i := farEvaluationPoint_pos z i
  have hx₁ (i : Fin d) : x i ≤ 1 := i.cases le_rfl (fun i ↦ (farEvaluationPoint_succ_lt z i).le)
  have hw₀ (α : InnerWeights d z.b) : 0 ≤ innerRealWeight x α :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx₀ i).le _
  have hw₁ (α : InnerWeights d z.b) : innerRealWeight x α ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hx₀ i).le _) (fun i _ ↦ pow_le_one₀ (hx₀ i).le (hx₁ i))
  have htz (α : InnerWeights d z.b) : t * innerRealWeight x α < 1 :=
    ((mul_le_of_le_one_right ht.le (hw₁ α)).trans ht₂).trans_lt (by norm_num)
  have hE : 0 < E := Finset.prod_pos fun α _ ↦ inv_pos.mpr (sub_pos.mpr (htz α))
  have hR : 0 < R := Finset.prod_pos fun i _ ↦ pow_pos (hx₀ i) _
  have hf : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hfac : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hcoef := sourceMultiplicity_mul_weight_le_eval z (fun i ↦ (hx₀ i).le) hx₁
  have hExp := completeWeight_mul_pow_le_prod ht.le hw₀ htz z.a
  rw [← eval_plethysmWeight_eq_completeWeight] at hExp
  have hprod : (t^z.a) * (z.sourceMultiplicity * R) ≤ (d.factorial : ℝ) * E := by
    refine (mul_le_mul_of_nonneg_left hcoef (pow_nonneg ht.le _)).trans ?_
    calc
      _ = (d.factorial : ℝ) * (t^z.a * (plethysmWeight d z.b z.a).eval₂ (Int.castRingHom ℝ) x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp hf.le
  have hlog := Real.log_le_log (mul_pos (pow_pos ht _) (mul_pos hF hR)) hprod
  rw [Real.log_mul (pow_ne_zero _ ht.ne') (mul_pos hF hR).ne', Real.log_pow,
    Real.log_mul hF.ne' hR.ne', Real.log_mul hf.ne' hE.ne'] at hlog
  have htlog : Real.log t = -Real.log W := Real.log_inv _
  rw [htlog] at hlog
  have hpress : Real.log E ≤ (2 : ℝ) * 2^(r+2) * z.a := by
    have hp := log_inner_euler_product_le (d := z.b) ht.le ht₂ (x := x)
      (show x 0 = 1 from rfl) (fun i ↦ (hx₀ i.succ).le) (farEvaluationPoint_succ_lt z)
    exact hp.trans ((mul_le_mul_of_nonneg_left (farEvaluation_tail_product_le z) (by positivity)).trans_eq
      (by dsimp [t, W]; field_simp [z.a_pos.ne', (Config_box_pos z).ne']))
  have hlogR := farEvaluation_shifted_log_lower z
  change -(((r : ℝ) + 2) * ((z.a : ℝ) + ((r : ℝ) + 3))) ≤ Real.log R at hlogR
  have ha : (1 : ℝ) ≤ z.a := by exact_mod_cast (show 1 ≤ z.a by have := z.a_ge_two; omega)
  have hfaclog := Real.log_nonneg hfac
  have hfaclog' := le_mul_of_one_le_right hfaclog ha
  have hpoly := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ ((r : ℝ)+2)*((r : ℝ)+3) by positivity)
  change Real.log z.sourceMultiplicity ≤ (z.a : ℝ) * Real.log W + _
  nlinarith only [hlog, hpress, hlogR, hfaclog', hpoly]

theorem sourceMultiplicity_farSourceLogInput (r : ℕ) :
    FarSourceLogInput (r := r) Configuration.sourceMultiplicity := by
  intro s _ hW
  refine ⟨(2 : ℝ) * 2^(r+2) + ((r : ℝ)+2) * ((r : ℝ)+4) +
    Real.log ((r+3).factorial : ℝ), ?_⟩
  exact ((tendsto_atTop.1 hW) 2).mono fun n hn ↦ sourceMultiplicity_log_upper (s n) hn

end Foulkes.FixedScale
