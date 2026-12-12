import Foulkes.FixedScale.Spatial.Count
import Mathlib.Analysis.PSeries

namespace Foulkes.FixedScale.Spatial

open Finset Filter Topology Real

noncomputable section

/-- Loss in the pressure when tilting count and then evaluating the linear
count term at its tilted mean. -/
def countTiltLoss {k d : ℕ} (S : Finset (Atom k d)) (ξ : ℝ) (v : Fin k → ℝ) :=
  pressure S 0 v - pressure S (-ξ) v - ξ * mean S (-ξ) v

private def tiltKernel (x : ℝ) : ℝ := 1-(1+x)*exp (-x)

private theorem tiltKernel_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ tiltKernel x ∧ tiltKernel x ≤ 1 ∧ tiltKernel x ≤ x^2 := by
  have h : (1+x)*exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact add_comm x 1 ▸ add_one_le_exp x
  refine ⟨sub_nonneg.mpr h,sub_le_self _ (by positivity),?_⟩
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (by positivity : 0 ≤ 1+x)
  unfold tiltKernel
  nlinarith only [hh]

private theorem tiltKernel_four {x : ℝ} (hx : 0 ≤ x) :
    tiltKernel x ≤ 4*(x/(1+x))^2 := by
  obtain ⟨_,h₁,h₂⟩ := tiltKernel_bounds hx
  have hp : 0 < 1+x := by positivity
  rcases le_total x 1 with h|h
  · have he : x/2 ≤ x/(1+x) := div_le_div_of_nonneg_left hx hp (by linarith only [h])
    have hh := pow_le_pow_left₀ (show 0 ≤ x/2 by positivity) he 2
    linarith only [h₂,hh]
  · have he : 1/2 ≤ x/(1+x) := (le_div_iff₀ hp).mpr (by linarith only [h])
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) he 2
    linarith only [h₁,hh]

private theorem tiltKernel_rpow {x : ℝ} (hx : 0 ≤ x) :
    tiltKernel x ≤ x^(3/2:ℝ) := by
  obtain ⟨_,h₁,h₂⟩ := tiltKernel_bounds hx
  rcases le_total x 1 with h|h
  · apply h₂.trans
    rw [← rpow_natCast, Nat.cast_ofNat]
    exact rpow_le_rpow_of_exponent_ge' hx h (by norm_num) (by norm_num)
  · exact h₁.trans (one_le_rpow h (by norm_num))

private theorem sum_tilt_axis {ξ : ℝ} (hξ : 0 ≤ ξ) (m : ℕ) :
    (∑ h ∈ range m, ξ^2/(1+((h:ℝ)+1)*ξ)^2) ≤ ξ := by
  calc
    _ ≤ ∑ h ∈ range m, ξ*((1+(h:ℝ)*ξ)⁻¹-(1+(((h+1:ℕ):ℝ))*ξ)⁻¹) := by
      refine sum_le_sum fun h _ ↦ ?_
      push_cast
      have hp : 0 < 1+(h:ℝ)*ξ := by positivity
      have hq : 0 < 1+((h:ℝ)+1)*ξ := by positivity
      rw [inv_sub_inv (ne_of_gt hp) (ne_of_gt hq)]
      rw [show (1+((h:ℝ)+1)*ξ)-(1+(h:ℝ)*ξ)=ξ by ring,← mul_div_assoc,← sq]
      apply div_le_div_of_nonneg_left (sq_nonneg ξ) (mul_pos hp hq)
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ hq.le
      linarith only [hξ]
    _ = ξ*(1-(1+(m:ℝ)*ξ)⁻¹) := by
      rw [← mul_sum,Finset.sum_range_sub']
      simp
    _ ≤ ξ := mul_le_of_le_one_right hξ (sub_le_self _ (by positivity))

def tiltMixedConstant : ℝ := ∑' h : ℕ, ((h:ℝ)+1)^(-3/2:ℝ)

private theorem mixed_summable : Summable (fun h : ℕ ↦ ((h:ℝ)+1)^(-3/2:ℝ)) := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private theorem tilt_power {k d : ℕ} {v : Fin k → ℝ} {ξ : ℝ}
    (a : Atom k d) (h : ℕ) :
    exp (logAt a (-ξ) v)^(h+1) = exp (-(((h:ℝ)+1)*ξ))*exp (logAt a 0 v)^(h+1) := by
  have he : logAt a (-ξ) v = -ξ + logAt a 0 v := by simp [logAt]
  rw [he,exp_add,mul_pow,← exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem countTiltLoss_hasSum {k d : ℕ} {S : Finset (Atom k d)} {v : Fin k → ℝ} {ξ : ℝ}
    (hS : NonemptyParts S) (hv : ∀ i, v i < 0) (hξ : 0 ≤ ξ) :
    HasSum (fun h : ℕ ↦
      (∑ a ∈ S, exp (logAt a 0 v)^(h+1))/((h:ℝ)+1) * tiltKernel (((h:ℝ)+1)*ξ))
      (countTiltLoss S ξ v) := by
  let l (h : ℕ) : ℝ := (h:ℝ)+1
  let p (u : ℝ) (h : ℕ) := ∑ a ∈ S, exp (logAt a u v)^(h+1)
  have hl (h : ℕ) : 0 < l h := by unfold l; positivity
  have hs (u : ℝ) (hu : u ≤ 0) : HasSum (fun h ↦ p u h/l h) (pressure S u v) := by
    simp only [p, sum_div]
    exact hasSum_sum fun a ha ↦ log_series (exp_pos _).le
      (exp_lt_one_iff.mpr (logAt_neg hu hv (hS a ha)))
  have hm : HasSum (p (-ξ)) (mean S (-ξ) v) :=
    hasSum_sum fun a ha ↦ density_series (logAt_neg (neg_nonpos.mpr hξ) hv (hS a ha))
  have hp (h : ℕ) : p (-ξ) h = exp (-(l h*ξ))*p 0 h := by
    unfold p
    rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ tilt_power a h
  have ht := ((hs 0 le_rfl).sub (hs (-ξ) (neg_nonpos.mpr hξ))).sub (hm.mul_left ξ)
  have he (h : ℕ) : p 0 h / l h - p (-ξ) h / l h - ξ*p (-ξ) h =
      (p 0 h/l h) * tiltKernel (l h*ξ) := by
    rw [hp]
    unfold tiltKernel
    field_simp [(hl h).ne']
    ring
  simp only [he] at ht
  exact ht

private theorem curvature_hasSum {z : ℝ} (hz : z < 0) :
    HasSum (fun h : ℕ ↦ ((h:ℝ)+1)*exp z^(h+1)) (binaryCurvature z) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) 1 (r:=exp z)
    (by rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_lt_one_iff.mpr hz)).mul_right (exp z)
  simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one,binaryCurvature,
    pow_succ (exp z),← mul_assoc,one_div,inv_mul_eq_div] at h ⊢
  simpa only [Nat.reduceAdd] using h

/-- The scaled tilted variance is at most twice the pressure loss. -/
theorem countTilt_variance_le {k d : ℕ} {S : Finset (Atom k d)} {v : Fin k → ℝ} {ξ : ℝ}
    (hS : NonemptyParts S) (hv : ∀ i, v i < 0) (hξ : 0 ≤ ξ) :
    ξ^2*(∑ a ∈ S, binaryCurvature (logAt a (-ξ) v)) ≤ 2*countTiltLoss S ξ v := by
  have h₁ := (hasSum_sum (s:=S) (fun a ha ↦ curvature_hasSum (logAt_neg (neg_nonpos.mpr hξ) hv
    (hS a ha)))).mul_left (ξ^2)
  have h₂ := (countTiltLoss_hasSum hS hv hξ).mul_left 2
  apply hasSum_le _ h₁ h₂
  intro h
  let l : ℝ := (h:ℝ)+1
  have hl : 0 < l := by unfold l; positivity
  have hx : 0 ≤ l*ξ := mul_nonneg hl.le hξ
  have hk : (l*ξ)^2*exp (-(l*ξ)) ≤ 2*tiltKernel (l*ξ) := by
    unfold tiltKernel
    rw [exp_neg,← div_eq_mul_inv,← div_eq_mul_inv]
    have hp : 0 < exp (l*ξ) := exp_pos _
    have he := quadratic_le_exp_of_nonneg hx
    field_simp [hp.ne']
    linarith only [he]
  simp_rw [tilt_power]
  rw [← mul_sum,← mul_assoc,← mul_assoc]
  let P := ∑ a ∈ S, exp (logAt a 0 v)^(h+1)
  have hP_eq : (∑ a ∈ S, exp (-(l*ξ))*exp (logAt a 0 v)^(h+1)) = exp (-(l*ξ))*P :=
    (mul_sum S _ _).symm
  rw [hP_eq]
  rw [← mul_assoc, mul_assoc 2]
  change ξ^2*l*exp (-(l*ξ))*P ≤ 2*(P/l*tiltKernel (l*ξ))
  have hP : 0 ≤ P := sum_nonneg fun _ _ ↦ by positivity
  have he := mul_le_mul_of_nonneg_right hk (div_nonneg hP hl.le)
  calc
    _ = (l*ξ)^2*exp (-(l*ξ))*(P/l) := by field_simp [hl.ne']
    _ ≤ _ := he.trans_eq (by ring)

/-- Uniform pressure bound for any finite part set without its empty part.
The first term bounds the contributions on coordinate axes. -/
theorem countTiltLoss_le {k d : ℕ} {S : Finset (Atom k d)} {v : Fin k → ℝ} {ξ : ℝ}
    (hS : NonemptyParts S) (hv : ∀ i, v i < 0) (hξ : 0 ≤ ξ) :
    countTiltLoss S ξ v ≤ 4*ξ*(∑ i, width v i) +
      (2:ℝ)^k*tiltMixedConstant*ξ^(3/2:ℝ)*volume v := by
  let l (h : ℕ) : ℝ := (h:ℝ)+1
  let p (u : ℝ) (h : ℕ) := ∑ a ∈ S, exp (logAt a u v)^(h+1)
  have hl (h : ℕ) : 0 < l h := by unfold l; positivity
  have ht := countTiltLoss_hasSum hS hv hξ
  apply le_of_tendsto ht.tendsto_sum_nat
  refine Eventually.of_forall fun m ↦ ?_
  let W := ∑ i, width v i
  let V := (2:ℝ)^k*volume v
  have hW : 0 ≤ W := sum_nonneg fun i _ ↦ zero_le_one.trans (width_ge hv i)
  have hV : 0 ≤ V := mul_nonneg (by positivity) (zero_le_one.trans (volume_ge hv))
  have hsum (h : ℕ) : p 0 h ≤ W/l h + V/(l h)^2 := by
    have hu := power_bound (u:=0) hS le_rfl hv h
    simp only [exp_zero,one_mul] at hu
    apply hu.trans
    rw [div_eq_mul_inv V,one_div]
    refine add_le_add ?_ le_rfl
    unfold W
    rw [sum_div]
    exact sum_le_sum fun i _ ↦ (le_div_iff₀ (hl h)).mpr (harmonic_le hv h i)
  calc
    _ ≤ ∑ h ∈ range m, (W/l h + V/(l h)^2)/l h * tiltKernel (l h*ξ) := by
      apply sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hsum h) (hl h).le)
        (tiltKernel_bounds (mul_nonneg (hl h).le hξ)).1
    _ ≤ ∑ h ∈ range m, (4*W*(ξ^2/(1+l h*ξ)^2) +
        (V*ξ^(3/2:ℝ))*((l h)^(-3/2:ℝ))) := by
      apply sum_le_sum
      intro h _
      rw [add_div,add_mul]
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left (tiltKernel_four (mul_nonneg (hl h).le hξ))
          (by positivity)).trans_eq ?_
        field_simp [(hl h).ne']
      · refine (mul_le_mul_of_nonneg_left (tiltKernel_rpow (mul_nonneg (hl h).le hξ))
          (by positivity)).trans_eq ?_
        rw [mul_rpow (hl h).le hξ,div_div,← pow_succ,← rpow_natCast]
        change V / (l h)^(3:ℝ) * ((l h)^(3/2:ℝ)*ξ^(3/2:ℝ)) = _
        calc
          _ = (V*ξ^(3/2:ℝ))*((l h)^(3/2:ℝ)/(l h)^(3:ℝ)) := by ring
          _ = _ := by rw [← rpow_sub (hl h)]; norm_num
    _ = 4*W*(∑ h ∈ range m, ξ^2/(1+l h*ξ)^2) +
        (V*ξ^(3/2:ℝ))*(∑ h ∈ range m, (l h)^(-3/2:ℝ)) := by
      rw [sum_add_distrib]
      exact congrArg₂ (·+·) (mul_sum (range m) _ (4*W)).symm (mul_sum (range m) _ (V*ξ^(3/2:ℝ))).symm
    _ ≤ 4*ξ*W + (2:ℝ)^k*tiltMixedConstant*ξ^(3/2:ℝ)*volume v := by
      have h₁ := mul_le_mul_of_nonneg_left (sum_tilt_axis hξ m) (show 0 ≤ 4*W by positivity)
      have h₂ := mul_le_mul_of_nonneg_left
        (mixed_summable.sum_le_tsum (range m) (fun h _ ↦ rpow_nonneg (hl h).le _))
        (show 0 ≤ V*ξ^(3/2:ℝ) by positivity)
      calc
        _ ≤ 4*W*ξ+(V*ξ^(3/2:ℝ))*tiltMixedConstant := add_le_add h₁ h₂
        _ = _ := by unfold V; ring

theorem tiltMixedConstant_nonneg : 0 ≤ tiltMixedConstant :=
  tsum_nonneg fun h ↦ rpow_nonneg (by positivity) _

/-- The same estimate with the count rounded or otherwise perturbed. -/
theorem untilted_objective_le {k d : ℕ} {S : Finset (Atom k d)} {v w : Fin k → ℝ} {ξ n : ℝ}
    (hS : NonemptyParts S) (hv : ∀ i, v i < 0) (hξ : 0 ≤ ξ) :
    objective S 0 w v ≤ objective S (-ξ) w v + ξ*n +
      (4*ξ*(∑ i, width v i) + (2:ℝ)^k*tiltMixedConstant*ξ^(3/2:ℝ)*volume v) +
      ξ*|mean S (-ξ) v-n| := by
  have h := countTiltLoss_le hS hv hξ
  have he := mul_le_mul_of_nonneg_left (le_abs_self (mean S (-ξ) v-n)) hξ
  unfold countTiltLoss at h
  unfold objective
  linarith only [h,he]

end
end Foulkes.FixedScale.Spatial
