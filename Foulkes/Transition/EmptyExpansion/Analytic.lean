import Foulkes.Transition.EmptyExpansion.Series
import Foulkes.Transition.EmptyMoments.Analytic
import Foulkes.Transition.EmptyComplex.Orbit

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Finset Real EmptyCenter EmptyTaylor EmptySign EmptyComplex
noncomputable section

variable {r : ℕ}

/-- The long-axis denominator and both numerator alphabets stay inside the
unit circle at the parameter point. -/
structure AxisAdmissible (q : Configuration r) (v s : ℂ) : Prop where
  axis_neg : v.re < 0
  numerator_a : ∀ i ∈ range q.a, (v*((q.b:ℂ)+i+1-s)).re < 0
  numerator_b : ∀ i ∈ range q.b, (v*((q.a:ℂ)+i+1-s)).re < 0

/-- Both positive-color alphabets stay inside the unit circle. -/
structure ColorAdmissible (q : Configuration r) (p : Fin (r+2) → ℂ) (ξ : ℂ) : Prop where
  color_a : ∀ i : PositiveAlphabet r q.a, (ξ+spatialLog i p).re < 0
  color_b : ∀ i : PositiveAlphabet r q.b, (ξ+spatialLog i p).re < 0

theorem AxisAdmissible.of_first {q : Configuration r} {v s : ℂ} (hv : v.re < 0)
    (hfirst : (v*((q.a:ℂ)+1-s)).re < 0) : AxisAdmissible q v s := by
  have h (n : ℕ) (hn : q.a ≤ n) (i : ℕ) : (v*((n:ℂ)+i+1-s)).re < 0 := by
    have he : (n:ℂ)+i+1-s = (q.a:ℂ)+1-s+((n:ℂ)-q.a+i) := by ring
    have hre : (v*((n:ℂ)-q.a+i)).re = v.re*((n:ℝ)-q.a+i) := by simp [Complex.mul_re]
    have hne : 0 ≤ (n:ℝ)-q.a+i := add_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (Nat.cast_nonneg _)
    rw [he,mul_add,Complex.add_re,hre]
    exact add_neg_of_neg_of_nonpos hfirst (mul_nonpos_of_nonpos_of_nonneg hv.le hne)
  exact ⟨hv,fun i _ => h q.b q.a_le_b i,fun i _ => h q.a le_rfl i⟩

private theorem spatialLog_move {d : ℕ} (i : PositiveAlphabet r d) (p : Fin (r+2) → ℂ)
    (φ : Fin (r+2) → ℝ) : spatialLog i (move p φ) = spatialLog i p+spatialLog i (phase φ) := by
  simp only [spatialLog,move,mul_add,sum_add_distrib]

theorem colorAdmissible_move_iff {q : Configuration r} {p : Fin (r+2) → ℂ} {ξ : ℂ}
    (φ : Fin (r+2) → ℝ) : ColorAdmissible q (move p φ) ξ ↔ ColorAdmissible q p ξ := by
  have h {d : ℕ} (i : PositiveAlphabet r d) : (ξ+spatialLog i (move p φ)).re = (ξ+spatialLog i p).re := by
    simp only [spatialLog_move,spatialLog_phase,Complex.add_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  exact ⟨fun c => ⟨fun i => h i ▸ c.color_a i,fun i => h i ▸ c.color_b i⟩,
    fun c => ⟨fun i => (h i).symm ▸ c.color_a i,fun i => (h i).symm ▸ c.color_b i⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Adding a fixed spatial phase preserves holomorphy in the log-radii. -/
theorem analyticAt_move {u : E} {p : E → Fin (r+2) → ℂ} (hp : AnalyticAt ℂ p u)
    (φ : Fin (r+2) → ℝ) : AnalyticAt ℂ (fun z => move (p z) φ) u :=
  analyticAt_pi_iff.mpr fun i => ((analyticAt_pi_iff.mp hp) i).add analyticAt_const

private theorem slit_of_log_neg {z : ℂ} (hz : z.re < 0) : 1-Complex.exp z ∈ Complex.slitPlane := by
  apply one_sub_slit_of_norm_lt_one
  rw [Complex.norm_exp]
  exact exp_lt_one_iff.mpr hz

private theorem analyticAt_logFactor {u : E} {f : E → ℂ} (hf : AnalyticAt ℂ f u)
    (h : (f u).re < 0) : AnalyticAt ℂ (fun z => Complex.log (1-Complex.exp (f z))) u :=
  (analyticAt_const.sub (analyticAt_cexp.comp hf)).clog (slit_of_log_neg h)

private theorem axisDenominator_neg {v : ℂ} (hv : v.re < 0) (i : ℕ) :
    (v*((i:ℂ)+1)).re < 0 := by
  have he : (v*((i:ℂ)+1)).re = v.re*((i:ℝ)+1) := by simp [Complex.mul_re]
  rw [he]
  exact mul_neg_of_neg_of_pos hv (by positivity)

private theorem analyticAt_axisLog {u : E} {v s : E → ℂ} (hv : AnalyticAt ℂ v u)
    (hs : AnalyticAt ℂ s u) {d n : ℕ} (h0 : (v u).re < 0)
    (h : ∀ i ∈ range d, (v u*((n:ℂ)+i+1-s u)).re < 0) :
    AnalyticAt ℂ (fun z => axisLogComplex (v z) d n 0 (s z)) u := by
  unfold axisLogComplex
  apply AnalyticAt.sub
  · apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i hi
    have harg : AnalyticAt ℂ (fun z => v z*((n:ℂ)+i+1-s z)) u := hv.mul (analyticAt_const.sub hs)
    simpa only [axisNumeratorAt,Complex.ofReal_zero,sub_zero] using (analyticAt_logFactor harg (h i hi)).contDiffAt
  · apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i _
    have harg : AnalyticAt ℂ (fun z => v z*((i:ℂ)+1)) u := hv.mul analyticAt_const
    simpa only [axisNumeratorAt,Nat.cast_zero,zero_add,Complex.ofReal_zero,sub_zero] using
      (analyticAt_logFactor harg (axisDenominator_neg h0 i)).contDiffAt

private theorem analyticAt_axisPressure {u : E} {v s : E → ℂ} (hv : AnalyticAt ℂ v u)
    (hs : AnalyticAt ℂ s u) {q : Configuration r} {t : ℝ} (h : AxisAdmissible q (v u) (s u)) :
    AnalyticAt ℂ (fun z => axisPressure q (v z) (s z) t) u :=
  (analyticAt_const.mul (analyticAt_axisLog hv hs h.axis_neg h.numerator_a)).add
    (analyticAt_const.mul (analyticAt_axisLog hv hs h.axis_neg h.numerator_b))

private theorem analyticAt_axisDifference {u : E} {v s : E → ℂ} (hv : AnalyticAt ℂ v u)
    (hs : AnalyticAt ℂ s u) {q : Configuration r} (h : AxisAdmissible q (v u) (s u)) :
    AnalyticAt ℂ (fun z => axisDifference q (v z) (s z)) u :=
  (analyticAt_axisLog hv hs h.axis_neg h.numerator_a).sub
    (analyticAt_axisLog hv hs h.axis_neg h.numerator_b)

private theorem analyticAt_joint_axis {u : E} {v s ξ : E → ℂ} (hv : AnalyticAt ℂ v u)
    (hs : AnalyticAt ℂ s u) (hξ : AnalyticAt ℂ ξ u) {q : Configuration r} {t : ℝ}
    (h : AxisAdmissible q (v u) (s u)) :
    AnalyticAt ℂ (fun z : E × ℂ => multiplier q (v z.1) (s z.1) (ξ z.1) t z.2) (u,0) ∧
    AnalyticAt ℂ (fun z : E × ℂ => insertionMultiplier q (v z.1) (s z.1) (ξ z.1) t z.2) (u,0) := by
  have hfst : AnalyticAt ℂ (Prod.fst : E × ℂ → E) (u,0) := analyticAt_fst
  have hv' := hv.comp hfst
  have hs' := hs.comp hfst
  have hξ' := hξ.comp hfst
  have hsum : AnalyticAt ℂ (fun z : E × ℂ => s z.1+z.2) (u,0) := hs'.add analyticAt_snd
  have hsum_ok : AxisAdmissible q (v (u, (0:ℂ)).1) (s (u, (0:ℂ)).1+(u,(0:ℂ)).2) := by simpa using h
  have hm : AnalyticAt ℂ (fun z : E × ℂ => multiplier q (v z.1) (s z.1) (ξ z.1) t z.2) (u,0) := by
    apply analyticAt_cexp.comp
    exact (((analyticAt_axisPressure (t:=t) hv' hsum hsum_ok).sub
      (analyticAt_axisPressure (t:=t) hv' hs' h)).sub (hξ'.mul analyticAt_snd))
  exact ⟨hm,hm.mul (analyticAt_axisDifference hv' hsum hsum_ok)⟩

private theorem color_norm_lt_one {d : ℕ} {p : Fin (r+2) → ℂ} {ξ : ℂ} (i : PositiveAlphabet r d)
    (h : (ξ+spatialLog i p).re < 0) :
    ‖Complex.exp ξ*positiveWeight (EmptyMoments.radii p) i‖ < 1 := by
  have he : Complex.exp ξ*positiveWeight (EmptyMoments.radii p) i = Complex.exp (ξ+spatialLog i p) := by
    simp only [spatialLog,EmptyMoments.radii,positiveWeight,Complex.exp_add,Complex.exp_sum,Complex.exp_nat_mul]
  rw [he,Complex.norm_exp]
  exact exp_lt_one_iff.mpr h

private theorem analyticAt_higher {u : E} {F : E × ℂ → ℂ} (hF : AnalyticAt ℂ F (u,0))
    {m : E → ℕ → ℂ} (hm : ∀ n, AnalyticAt ℂ (fun z => m z n) u) (k : ℕ) :
    AnalyticAt ℂ (fun z => higher k (fun y => F (z,y)) (m z)) u := by
  unfold higher
  apply ContDiffAt.analyticAt
  apply ContDiffAt.sum
  intro n _
  exact ((analyticAt_const.mul (EmptyMoments.analyticAt_iteratedDeriv_count hF (n+1))).mul
    (hm (n+1))).contDiffAt

/-- The finite Taylor correction is holomorphic in all its saddle data. -/
theorem analyticAt_correction {u : E} {p : E → Fin (r+2) → ℂ} {s ξ : E → ℂ}
    (q : Configuration r) (t : ℝ) (k : ℕ) (hp : AnalyticAt ℂ p u) (hs : AnalyticAt ℂ s u)
    (hξ : AnalyticAt ℂ ξ u) (hAxis : AxisAdmissible q (p u 0) (s u))
    (hColor : ColorAdmissible q (p u) (ξ u)) :
    AnalyticAt ℂ (fun z => correction q t (s z) (ξ z) (p z) k) u := by
  have hA := analyticAt_joint_axis (t:=t) ((analyticAt_pi_iff.mp hp) 0) hs hξ hAxis
  have ha := fun i => color_norm_lt_one i (hColor.color_a i)
  have hb := fun i => color_norm_lt_one i (hColor.color_b i)
  exact (analyticAt_higher hA.2 (EmptyMoments.analyticAt_center_moment hp hξ hs q t ha hb) k).sub
    (analyticAt_higher hA.1 (EmptyMoments.analyticAt_center_shell_moment hp hξ hs q t ha hb) k)

private theorem analyticAt_centered {u : E} {f h : E → ℂ} (hf : AnalyticAt ℂ f u)
    (hh : AnalyticAt ℂ h u) (h₀ : (f u).re < 0) (h₁ : (f u+h u).re < 0) :
    AnalyticAt ℂ (fun z => centered (f z) (h z)) u := by
  have he := analyticAt_cexp.comp hf
  have hd := he.div (analyticAt_const.sub he) (one_sub_cexp_ne_zero h₀)
  exact (((analyticAt_logFactor (hf.add hh) h₁).neg.sub (analyticAt_logFactor hf h₀).neg).sub (hd.mul hh))

private theorem analyticAt_endpointCenter {u : E} {p : E → Fin (r+2) → ℂ} {s ξ : E → ℂ}
    (hp : AnalyticAt ℂ p u) (hs : AnalyticAt ℂ s u) (hξ : AnalyticAt ℂ ξ u) (φ : Fin (r+2) → ℝ)
    (d n : ℕ) (h₀ : (p u 0).re < 0) (h₁ : (move (p u) φ 0).re < 0)
    (hn : ∀ i ∈ range d, (p u 0*((n:ℂ)+i+1-s u)).re < 0)
    (hn' : ∀ i ∈ range d, (move (p u) φ 0*((n:ℂ)+i+1-s u)).re < 0)
    (hcol : ∀ i : PositiveAlphabet r d, (ξ u+spatialLog i (p u)).re < 0)
    (hcol' : ∀ i : PositiveAlphabet r d, (ξ u+spatialLog i (move (p u) φ)).re < 0) :
    AnalyticAt ℂ (fun z => endpointCenter d n (s z) (ξ z) (p z) φ) u := by
  have hp₀ := (analyticAt_pi_iff.mp hp) 0
  unfold endpointCenter axisSum
  apply AnalyticAt.add
  · apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i hi
    have hAxis {f : E → ℂ} (hf : AnalyticAt ℂ f u) (hv : (p u 0*f u).re < 0)
        (hv' : (move (p u) φ 0*f u).re < 0) :
        AnalyticAt ℂ (fun z => centered (p z 0*f z) (phase φ 0*f z)) u :=
      analyticAt_centered (hp₀.mul hf) (analyticAt_const.mul hf) hv (by simpa only [move,add_mul] using hv')
    exact ((hAxis analyticAt_const (axisDenominator_neg h₀ i) (axisDenominator_neg h₁ i)).sub
      (hAxis (analyticAt_const.sub hs) (hn i hi) (hn' i hi))).contDiffAt
  · apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i _
    have hL : AnalyticAt ℂ (fun z => spatialLog i (p z)) u := by
      apply ContDiffAt.analyticAt
      apply ContDiffAt.sum
      intro j _
      exact (analyticAt_const.mul ((analyticAt_pi_iff.mp hp) j)).contDiffAt
    have hArg : AnalyticAt ℂ (fun z => ξ z+spatialLog i (p z)) u := hξ.add hL
    exact (analyticAt_centered hArg analyticAt_const (hcol i) (by
      simpa only [spatialLog_move,add_assoc] using hcol' i)).contDiffAt

/-- The centered spatial exponent is holomorphic with the phase fixed. -/
theorem analyticAt_mixedCenter {u : E} {p : E → Fin (r+2) → ℂ} {s ξ : E → ℂ}
    (q : Configuration r) (t : ℝ) (φ : Fin (r+2) → ℝ) (hp : AnalyticAt ℂ p u)
    (hs : AnalyticAt ℂ s u) (hξ : AnalyticAt ℂ ξ u) (hAxis : AxisAdmissible q (p u 0) (s u))
    (hMove : AxisAdmissible q (move (p u) φ 0) (s u)) (hColor : ColorAdmissible q (p u) (ξ u)) :
    AnalyticAt ℂ (fun z => mixedCenter q t (s z) (ξ z) (p z) φ) u := by
  have hc := (colorAdmissible_move_iff φ).mpr hColor
  exact (analyticAt_const.mul (analyticAt_endpointCenter hp hs hξ φ q.a q.b hAxis.axis_neg
    hMove.axis_neg hAxis.numerator_a hMove.numerator_a hColor.color_a hc.color_a)).add
    (analyticAt_const.mul (analyticAt_endpointCenter hp hs hξ φ q.b q.a hAxis.axis_neg
      hMove.axis_neg hAxis.numerator_b hMove.numerator_b hColor.color_b hc.color_b))

section Orbit

variable {q : Configuration r} {t : ℝ} {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ}
variable (C : Center q.a q.b t w ν ρ s₀ D T) {p : Fin (r+2) → ℂ} (hp : p ∈ orbitDisk w ν ρ)
variable (φ : Fin (r+2) → ℝ)
include hp

theorem analyticAt_correction_glob (k : ℕ) (hAxis : AxisAdmissible q (move p φ 0) (C.Sglob p))
    (hColor : ColorAdmissible q p (C.Xiglob p)) :
    AnalyticAt ℂ (fun z => correction q t (C.Sglob z) (C.Xiglob z) (move z φ) k) p :=
  analyticAt_correction q t k (analyticAt_move analyticAt_id φ) (C.analytic_Sglob p hp)
    (C.analytic_Xiglob p hp) hAxis ((colorAdmissible_move_iff φ).mpr hColor)

theorem analyticAt_mixedCenter_glob (hAxis : AxisAdmissible q (p 0) (C.Sglob p))
    (hMove : AxisAdmissible q (move p φ 0) (C.Sglob p)) (hColor : ColorAdmissible q p (C.Xiglob p)) :
    AnalyticAt ℂ (fun z => mixedCenter q t (C.Sglob z) (C.Xiglob z) z φ) p :=
  analyticAt_mixedCenter q t φ analyticAt_id (C.analytic_Sglob p hp) (C.analytic_Xiglob p hp)
    hAxis hMove hColor

theorem analyticAt_complexInsertion_glob (hAxis : AxisAdmissible q (move p φ 0) (C.Sglob p))
    (hColor : ColorAdmissible q p (C.Xiglob p)) :
    AnalyticAt ℂ (fun z => complexInsertion q.a q.b (move z φ) (C.Sglob z) (C.Xiglob z)) p := by
  have hc := (colorAdmissible_move_iff φ).mpr hColor
  exact analyticAt_complexInsertion (analyticAt_move analyticAt_id φ) (C.analytic_Sglob p hp)
    (C.analytic_Xiglob p hp) q.a_le_b hAxis.axis_neg
    (fun j hj => hAxis.numerator_b j (mem_range.mpr ((mem_range.mp hj).trans_le (Nat.sub_le _ _))))
    hc.color_a hc.color_b

theorem analyticAt_inserted_glob (k : ℕ) (hAxis : AxisAdmissible q (move p φ 0) (C.Sglob p))
    (hColor : ColorAdmissible q p (C.Xiglob p)) :
    AnalyticAt ℂ (fun z => inserted q t (C.Sglob z) (C.Xiglob z) (move z φ) k) p :=
  (analyticAt_complexInsertion_glob C hp φ hAxis hColor).add (analyticAt_correction_glob C hp φ k hAxis hColor)

end Orbit
end
end Foulkes.FixedScale.Transition.EmptyExpansion
