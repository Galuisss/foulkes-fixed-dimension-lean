import Foulkes.FixedScale.LargeBox.Kernel

namespace Foulkes.FixedScale.LargeBox
open Finset Real MeasureTheory Filter Topology
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {N D : ℕ → ℕ}
    (Z : ∀ t, Saddle (s t) (N t) (D t)) {A : ℝ}

def Saddle.halfForm {n d : ℕ} {x : Configuration r} (z : Saddle x n d) (v : Phases r) :=
  z.quadratic (z.scale v 0) (spatialPhase (z.scale v)) / 2

def Growing : Prop :=
  ∀ i, Tendsto (fun t => (Z t).massScale i) atTop atTop

theorem Growing.in_domain {Z : ∀ t, Saddle (s t) (N t) (D t)}
    (hg : Growing Z) (v : Phases r) :
    ∀ᶠ t in atTop, (Z t).scale v ∈ (Z t).domain := by
  have h : ∀ᶠ t in atTop, ∀ i, |v i| / √((Z t).massScale i) ≤ 1 := by
    apply eventually_all.mpr
    intro i
    exact ((tendsto_const_nhds (x:=|v i|)).div_atTop
      (Real.tendsto_sqrt_atTop.comp (hg i))).eventually (ge_mem_nhds zero_lt_one)
  exact h.mono fun t ht => (Z t).mem_domain v ht

theorem Growing.cubic_vanish {Z : ∀ t, Saddle (s t) (N t) (D t)}
    (hg : Growing Z) (v : Phases r) :
    Tendsto (fun t => N t * (Z t).diagonalCube ((Z t).scale v 0)
      (spatialPhase ((Z t).scale v))) atTop (𝓝 0) := by
  simp_rw [Saddle.scaled_cube]
  simpa using tendsto_finsetSum (univ : Finset (Fin (r+3))) (fun i _ =>
    (tendsto_const_nhds (x:=|v i|^3)).div_atTop (Real.tendsto_sqrt_atTop.comp (hg i)))

theorem kernel_limit (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (hg : Growing Z) (v : Phases r) {q : ℝ}
    (hq : Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 q)) :
    Tendsto (fun t => (Z t).kernel ((Z t).scale v)) atTop (𝓝 (Complex.ofReal (exp (-q)))) := by
  have herr : Tendsto (fun t => (Z t).centeredLog ((Z t).scale v 0)
      (spatialPhase ((Z t).scale v)) + Complex.ofReal ((Z t).halfForm v)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto
        (fun t => Saddle.thirdBound r A * (N t * (Z t).diagonalCube ((Z t).scale v 0)
          (spatialPhase ((Z t).scale v)))) atTop (𝓝 0) from by
        simpa using (hg.cubic_vanish v).const_mul (Saddle.thirdBound r A))
    filter_upwards [h] with t ht
    simp only [Saddle.halfForm,Complex.ofReal_div,Complex.ofReal_ofNat,← mul_assoc]
    exact (Z t).log_gaussian _ _ ht rfl
  have hlog := herr.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hq)
  simp only [Function.comp_def,add_sub_cancel_right,zero_sub] at hlog
  rw [Complex.ofReal_exp,Complex.ofReal_neg]
  apply (Complex.continuous_exp.continuousAt.tendsto.comp hlog).congr'
  filter_upwards [hg.in_domain v] with t ht
  rw [Saddle.kernel,Set.indicator_of_mem ht]
  rfl

/-- Local limit of the centered Euler product for growing loads. Each
row uses its own central scale, including rows sparse compared with n. -/
theorem integral_limit (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z)
    {q : Phases r → ℝ} (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    Tendsto (fun t => (∏ i, (Z t).sizes i) • ∫ v, (Z t).kernel v)
      atTop (𝓝 (Complex.ofReal (∫ v, exp (-q v)))) := by
  have hA := h.exists.choose_spec.one
  have hl := tendsto_anisotropic_integral (E:=Phases r) volume (Saddle.damping_pos (r:=r) hA)
    (fun t => (Z t).scale) (Eventually.of_forall fun t => (Z t).scale_det_pos.ne')
    (f:=fun t => (Z t).kernel) (g:=fun v => Complex.ofReal (exp (-q v)))
    (Eventually.of_forall fun t => (Z t).kernel_measurable)
    (Eventually.of_forall fun v => kernel_limit Z h hg v (hq v))
    (h.mono fun t ht => Eventually.of_forall fun v => (Z t).majorant ht v)
  rw [integral_complex_ofReal] at hl
  exact hl.congr fun t => by
    rw [abs_of_pos (inv_pos.mpr (Z t).scale_det_pos),(Z t).scale_det,inv_inv]

end
end Foulkes.FixedScale.LargeBox
