import Foulkes.FixedScale.Spatial.OrbitCenter

namespace Foulkes.FixedScale.Transition.ActiveShell

open Finset Real Spatial Walls
open LargeBox.Saddle (chord norm_chord chord_bound)

noncomputable section

def ratio (q : ℂ) (θ : ℝ) : ℂ := (1-q)/(1-q*chord θ)

theorem denom_lower {q : ℂ} (θ : ℝ) : 1-‖q‖ ≤ ‖1-q*chord θ‖ := by
  simpa only [norm_one,norm_mul,norm_chord,mul_one] using
    norm_sub_norm_le (1 : ℂ) (q*chord θ)

theorem denom_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (θ : ℝ) : 1-q*chord θ ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hq).trans_le (denom_lower θ))

theorem ratio_sub_one {q : ℂ} (hq : ‖q‖ < 1) (θ : ℝ) :
    ‖ratio q θ-1‖ ≤ 2*‖q‖*|θ|/(1-‖q‖) := by
  rw [ratio,div_sub_one (denom_ne_zero hq θ),
    show (1-q)-(1-q*chord θ) = q*(chord θ-1) by ring,norm_div,norm_mul]
  refine (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq) (denom_lower θ)).trans ?_
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq.le)
  linarith only [mul_le_mul_of_nonneg_left (chord_bound θ) (norm_nonneg q)]

theorem norm_ratio_exp {z : ℂ} (hz : z.re < 0) (θ : ℝ) :
    ‖ratio (Complex.exp z) θ‖ ≤ Real.exp (2*Real.exp z.re*|z.im|/(1-Real.exp z.re)) := by
  have hs : 0 < 1-Real.exp z.re := sub_pos.mpr (exp_lt_one_iff.mpr hz)
  have he : Complex.exp z = (Real.exp z.re:ℂ)*chord z.im := by
    rw [chord,Complex.ofReal_exp,← Complex.exp_add,mul_comm Complex.I,Complex.re_add_im]
  have hdiff : ‖(Real.exp z.re:ℂ)-Complex.exp z‖ ≤ 2*Real.exp z.re*|z.im| := by
    rw [norm_sub_rev,he,← mul_sub_one,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le]
    linarith only [mul_le_mul_of_nonneg_left (chord_bound z.im) (exp_pos z.re).le]
  rw [ratio,norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) hs (by
    simpa only [Complex.norm_exp] using denom_lower (q:=Complex.exp z) θ)).trans ?_
  have hnum := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (Real.exp z.re:ℂ) (Complex.exp z)
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hs.le] at hnum
  refine (div_le_div_of_nonneg_right (hnum.trans (add_le_add_right hdiff _)) hs.le).trans ?_
  rw [add_div,div_self hs.ne']
  simpa only [add_comm (1:ℝ)] using add_one_le_exp (2*exp z.re*|z.im|/(1-exp z.re))

theorem norm_prod_le_exp_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ) (h : ι → ℝ)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ exp (h i)) :
    ‖∏ i ∈ S, f i‖ ≤ exp (∑ i ∈ S, h i) := by
  rw [norm_prod,exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) hf

theorem norm_prod_sub_one {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖(∏ i ∈ S, f i)-1‖ ≤
      (∑ i ∈ S, ‖f i-1‖)*exp (∑ i ∈ S, ‖f i-1‖) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let T := ∑ j ∈ S, ‖f j-1‖
    have hT : 0 ≤ T := sum_nonneg fun _ _ => norm_nonneg _
    have hfi : ‖f i‖ ≤ exp ‖f i-1‖ := by
      have ht := norm_le_norm_sub_add (f i) (1:ℂ)
      rw [norm_one] at ht
      exact ht.trans (add_one_le_exp _)
    rw [prod_insert hi,sum_insert hi,
      show f i*(∏ j ∈ S, f j)-1 = f i*((∏ j ∈ S, f j)-1)+(f i-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    change ‖f i‖*‖(∏ j ∈ S, f j)-1‖+‖f i-1‖ ≤ _
    calc
      _ ≤ exp ‖f i-1‖*(T*exp T)+‖f i-1‖ :=
        add_le_add_left (mul_le_mul hfi ih (norm_nonneg _) (exp_pos _).le) _
      _ = T*exp (‖f i-1‖+T)+‖f i-1‖ := by rw [exp_add]; ring
      _ ≤ (‖f i-1‖+T)*exp (‖f i-1‖+T) := by
        rw [add_mul,add_comm]
        exact add_le_add_left (le_mul_of_one_le_right (norm_nonneg (f i-1))
          (one_le_exp_iff.mpr (add_nonneg (norm_nonneg (f i-1)) hT))) _

/-- The phase bound controls the small-angle error. The bound on the
modulus takes over where the phase bound reaches one. -/
theorem norm_prod_sub_one_of_dual {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    {A B H : ℝ} (hH : 0 < H) (hAB : A*B ≤ 1)
    (hA : (∑ i ∈ S, ‖f i-1‖) ≤ A*H) (hB : ‖∏ i ∈ S, f i‖ ≤ exp (B/H)) :
    ‖(∏ i ∈ S, f i)-1‖ ≤ (exp 1+1)*(A*H) := by
  have hsum : 0 ≤ ∑ i ∈ S, ‖f i-1‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hAH := hsum.trans hA
  by_cases hs : A*H ≤ 1
  · refine (norm_prod_sub_one S f).trans ?_
    exact (mul_le_mul hA (exp_le_exp.mpr (hA.trans hs)) (by positivity) (by positivity)).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hAH))
  · have hBA : B/H ≤ 1 := by
      apply (div_le_one hH).mpr
      have hpos : 0 < A := pos_of_mul_pos_left (zero_lt_one.trans (lt_of_not_ge hs)) hH.le
      exact le_of_mul_le_mul_left (hAB.trans (lt_of_not_ge hs).le) hpos
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    exact (add_le_add_left (hB.trans (exp_le_exp.mpr hBA)) 1).trans
      (le_mul_of_one_le_right (by positivity) (lt_of_not_ge hs).le)

end
end Foulkes.FixedScale.Transition.ActiveShell
