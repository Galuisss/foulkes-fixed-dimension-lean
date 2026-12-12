import Foulkes.Transition.EmptyTaylor.Powers

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Finset Filter Topology Real Spatial CountCurve
noncomputable section

variable {r : ℕ}

theorem exp_axisPressure_nat (x : Configuration r) (p : ℂ) (t : ℝ) {j : ℕ}
    (hja : j ≤ x.a) :
    Complex.exp (axisPressure x p (j:ℂ) t) = axisMixValue x j t (Complex.exp p) := by
  have hShift (d n : ℕ) : axisLogComplex p d n 0 (j:ℂ) = axisLogComplex p d n j 0 := by
    simp only [axisLogComplex,axisNumeratorAt,Complex.ofReal_zero,sub_zero,Complex.ofReal_natCast]
  rw [axisPressure,complexMixedAxisPressure,hShift,hShift,axisLogComplex_eq_axisSeriesLog _ _ _ (hja.trans x.a_le_b),
    axisLogComplex_eq_axisSeriesLog _ _ _ hja,axisMixValue]

/-- At a real center, recover the upper bound for the shifted
normalizer from the tangent bound at the nearest lower integer. -/
theorem real_axis_prefactor_le (x : Configuration r) {ν s ξ t R : ℝ} {p : ℂ}
    (hν : ν < 0) (ht : t ∈ Set.Icc 0 1) (hp : p.re = ν)
    (hs₀ : 0 ≤ s) (hsa : s < (x.a:ℝ)+1)
    (hξ : ξ = interpolatedCountTilt x.a x.b ν t s)
    (hR : 4*exp 1 ≤ R)
    (hF : DifferentiableOn ℂ (multiplier x p (s:ℂ) (ξ:ℂ) t) (Metric.closedBall 0 R))
    (hFb : ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖multiplier x p (s:ℂ) (ξ:ℂ) t u‖ ≤ exp 1) :
    ‖Complex.exp (axisPressure x p (s:ℂ) t-(s:ℂ)*(ξ:ℂ))‖ ≤
      exp 1*exp (mixedAxisPressure x ν t s-s*ξ) := by
  let F := multiplier x p (s:ℂ) (ξ:ℂ) t
  let j := ⌊s⌋₊
  let u : ℂ := (j:ℂ)-(s:ℂ)
  have hj := Nat.floor_le hs₀
  change (j:ℝ) ≤ s at hj
  have hj' : s < (j:ℝ)+1 := Nat.lt_floor_add_one s
  have hja : j ≤ x.a := by
    have h := hj.trans_lt hsa
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  have hjb := hja.trans x.a_le_b
  have hsb : s < (x.b:ℝ)+1 := hsa.trans_le (by
    have h : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
    linarith only [h])
  have hU : ‖u‖ ≤ 1 := by
    rw [show u = (((j:ℝ)-s : ℝ):ℂ) by dsimp [u]; push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hj)]
    linarith only [hj']
  have he : (2:ℝ) ≤ exp 1 := by simpa only [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
  have hR₀ : 0 < R := by linarith only [he,hR]
  have hSmall := norm_sub_countTaylor_le hR₀ hF (fun w hw => hFb w (Metric.sphere_subset_closedBall hw))
    (hU.trans (by linarith only [he,hR] : 1 ≤ R/2)) 0
  have hF₀ : F 0 = 1 := by simp [F,multiplier]
  change ‖F u-countTaylor F 0 u‖ ≤ 2*exp 1*(‖u‖/R)^1 at hSmall
  rw [countTaylor_zero,hF₀,pow_one] at hSmall
  have hSmall' : ‖F u-1‖ ≤ 1/2 := by
    refine hSmall.trans ?_
    have h := mul_le_mul_of_nonneg_left hU (show 0 ≤ 2*exp 1 by positivity)
    rw [← mul_div_assoc,div_le_iff₀ hR₀]
    linarith only [h,hR]
  have hnorm : 1/2 ≤ ‖F u‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (F u)
    rw [norm_one,norm_sub_rev] at hh
    linarith only [hh,hSmall']
  have hInv : exp (-1) ≤ ‖F u‖ := by
    rw [exp_neg]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<2) he).trans (by simpa only [one_div] using hnorm)
  let E := Complex.exp (axisPressure x p (s:ℂ) t-(s:ℂ)*(ξ:ℂ))
  have hAct : E*F u = axisMixValue x j t (Complex.exp p)*Complex.exp (-(j:ℂ)*(ξ:ℂ)) := by
    unfold E F multiplier
    rw [← exp_axisPressure_nat x p t hja,← Complex.exp_add,← Complex.exp_add,
      show (s:ℂ)+u = j by unfold u; ring]
    congr 1
    unfold u
    ring
  have hT := norm_axisMixValue_le_tangent x hν ht.1 ht.2 hsa hsb (q:=Complex.exp p)
    (by rw [Complex.norm_exp,hp]) j hja hjb
  have hB : ‖E‖*‖F u‖ ≤ exp (mixedAxisPressure x ν t s-s*ξ) := by
    rw [← norm_mul,hAct,norm_mul,Complex.norm_exp]
    have hE : (-(j:ℂ)*(ξ:ℂ)).re = -(j:ℝ)*ξ := by simp [Complex.mul_re]
    rw [hE]
    refine (mul_le_mul_of_nonneg_right hT (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← hξ]
    congr 1
    ring
  have hBound := (mul_le_mul_of_nonneg_left hInv (norm_nonneg E)).trans hB
  refine le_of_mul_le_mul_right (hBound.trans_eq ?_) (exp_pos (-1))
  rw [mul_assoc,← exp_add,← exp_add]
  congr 1
  ring

theorem eventually_real_axis_prefactor_le (q : CaseSequence r) (ref : ℕ → Sample r) (ν s₀ : ℕ → ℝ)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hR : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    {C D η ε : ℝ} (hC : 1 ≤ C) (hD : 0 < D) (hη : 0 < η)
    (hε : 0 < ε) (hε₀ : ε ≤ 1/32) (hε₁ : 16*ε ≤ η/(C*D))
    (hH₁ : ∀ᶠ n in atTop, log (q n).a ≤ D*(q n).hScale)
    (hν : ∀ᶠ n in atTop, 1/(C*(q n).aScale) ≤ -ν n ∧ -ν n ≤ C/(q n).aScale)
    (hs₀ : ∀ᶠ n in atTop, 0 ≤ s₀ n ∧ s₀ n ≤ (1-η)*((q n).a:ℝ))
    (href : ∀ᶠ n in atTop, (q n).m ≤ (ref n).w 0 ∧
      (q n).aScale ≤ C*width (ref n).z.v 0 ∧ width (ref n).z.v 0 ≤ C*(q n).aScale) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ V : LargeBox.Phases r, ‖V‖ ≤ ((q n).a:ℝ)^ε →
      let p := (ν n:ℂ)+((ref n).phi false V 0:ℂ)*Complex.I
      let ξ := interpolatedCountTilt (q n).a (q n).b (ν n) t (s₀ n)
      ‖Complex.exp (axisPressure (q n) p (s₀ n:ℂ) t-(s₀ n:ℂ)*(ξ:ℂ))‖ ≤
        exp 1*exp (mixedAxisPressure (q n) (ν n) t (s₀ n)-s₀ n*ξ) := by
  have ha' : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hRW := ((tendsto_rpow_atTop (by positivity : 0 < 1/2+4*ε)).comp ha').eventually_ge_atTop (4*exp 1)
  filter_upwards [hRW,hν,hs₀,eventually_actual_disk_bound q ref ν s₀ ha hn hR hH
    hC hD hη (le_rfl : (0:ℝ) ≤ 0) hε hε₀ hε₁ hH₁ hν hs₀ href] with n hRW hν hs₀ hb
  intro t ht V hV
  dsimp only
  let ξ := interpolatedCountTilt (q n).a (q n).b (ν n) t (s₀ n)
  let p := (ν n:ℂ)+((ref n).phi false V 0:ℂ)*Complex.I
  have hA : 0 < (q n).aScale := div_pos ((q n).normal_m_pos (hn n)) (q n).scale_pos
  have hC' := zero_lt_one.trans_le hC
  have hneg : ν n < 0 := by linarith only [(div_pos zero_lt_one (mul_pos hC' hA)).trans_le hν.1]
  have hs : s₀ n < ((q n).a:ℝ)+1 := by
    have h := mul_nonneg hη.le (q n).a_pos.le
    linarith only [hs₀.2,h]
  have hξ : (ξ:ℂ) = EmptyComplex.tilt (q n).a (q n).b t (ν n:ℂ) (s₀ n:ℂ) :=
    (EmptyComplex.tilt_ofReal _ _ _ _ _).symm
  have hp : p.re = ν n := by simp [p,Complex.mul_re]
  have hnear : ‖(ν n:ℂ)-(ν n:ℂ)‖ ≤ C*((q n).a:ℝ)^(-ε)/(q n).aScale := by
    simp only [sub_self,norm_zero]
    positivity
  obtain ⟨⟨hF,hFb⟩,_⟩ := hb ht hnear (by simp) hξ V hV
  exact real_axis_prefactor_le (q n) hneg ht hp hs₀.1 hs rfl hRW hF hFb

end
end Foulkes.FixedScale.Transition.EmptyTaylor
