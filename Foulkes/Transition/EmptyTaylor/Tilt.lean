import Foulkes.Transition.EmptyTaylor.Axis
import Foulkes.Transition.EmptyComplex.Axis

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Finset Real
noncomputable section

variable {r : ℕ}

theorem complexAxisTilt_eq_sum (p s : ℂ) (d n : ℕ) :
    complexAxisTilt d n p s =
      p*∑ i ∈ range d, Complex.exp (p*((n:ℂ)+i+1-s))/(1-Complex.exp (p*((n:ℂ)+i+1-s))) := by
  unfold complexAxisTilt
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show (n:ℂ)+i+1-s = (n:ℂ)+i-s+1 by ring]
  rfl

theorem complexAxisTilt_norm_le {p s : ℂ} (hp : p.re < 0) (d n : ℕ)
    (hsmall : atomBound p s n 0 ≤ 1/2) :
    ‖complexAxisTilt d n p s‖ ≤ 2*atomBound p s n 0 * (‖p‖/(1-exp p.re)) := by
  rw [complexAxisTilt_eq_sum,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg p)).trans ?_
  let W := atomBound p s n 0
  have hpoint (i : ℕ) :
      ‖Complex.exp (p*((n:ℂ)+i+1-s))/(1-Complex.exp (p*((n:ℂ)+i+1-s)))‖ ≤
        2*W*exp p.re^i := by
    let z := Complex.exp (p*((n:ℂ)+i+1-s))
    have hU : ‖z‖ ≤ W*exp p.re^i := by
      simpa only [W,z,add_zero] using numerator_atom_bound p s n i (by simp : ‖(0:ℂ)‖ ≤ 0)
    have hz : W*exp p.re^i ≤ 1/2 := (mul_le_of_le_one_right (exp_pos _).le
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hp.le))).trans hsmall
    refine (EmptyComplex.norm_geometricMean_le (hz.trans_lt one_half_lt_one) hU).trans ?_
    have hQ : 0 ≤ W*exp p.re^i := by unfold W atomBound; positivity
    rw [div_le_iff₀ (by linarith only [hz] : 0 < 1-W*exp p.re^i)]
    have h := mul_nonneg hQ (show 0 ≤ 1-2*(W*exp p.re^i) by linarith only [hz])
    nlinarith only [h]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hpoint i)) (norm_nonneg p)).trans
  rw [← mul_sum]
  have hg := exp_lt_one_iff.mpr hp
  have hs : ∑ i ∈ range d, exp p.re^i ≤ (1-exp p.re)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (exp_pos _).le hg]
    exact (summable_geometric_of_lt_one (exp_pos _).le hg).sum_le_tsum _
      (fun _ _ => by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num) (exp_pos _).le)) (norm_nonneg p)).trans_eq (by
      unfold atomBound
      rw [div_eq_mul_inv]
      ring)

theorem mixedTilt_norm_le (x : Configuration r) {p s : ℂ} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hp : p.re < 0) (hsmall : atomBound p s x.a 0 ≤ 1/2) :
    ‖EmptyComplex.tilt x.a x.b t p s‖ ≤ 2*atomBound p s x.a 0*(‖p‖/(1-exp p.re)) := by
  have hW := atomBound_mono_degree hp.le s x.a_le_b 0
  have h0 := complexAxisTilt_norm_le hp x.a x.b (hW.trans hsmall)
  have h1 := complexAxisTilt_norm_le hp x.b x.a hsmall
  have hratio : 0 ≤ ‖p‖/(1-exp p.re) :=
    div_nonneg (norm_nonneg _) (sub_pos.mpr (exp_lt_one_iff.mpr hp)).le
  have h0' := h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num)) hratio)
  have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  unfold EmptyComplex.tilt
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht0,abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h0' ht0)
    (mul_le_mul_of_nonneg_left h1 ht.1)).trans_eq (by ring)

theorem phase_tilt_diff_le (x : Configuration r) (p s : ℂ) {t P D W : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hP : 0 < P) (hW₀ : 0 ≤ W) (hW : W ≤ 1/2)
    (hneg : ∀ v ∈ Metric.closedBall (0:ℂ) P, (p+v).re < 0)
    (htail : ∀ v ∈ Metric.closedBall (0:ℂ) P, atomBound (p+v) s x.a 0 ≤ W)
    (hwidth : ∀ v ∈ Metric.closedBall (0:ℂ) P, ‖p+v‖/(1-exp (p+v).re) ≤ D)
    {v : ℂ} (hv : ‖v‖ ≤ P/2) :
    ‖EmptyComplex.tilt x.a x.b t (p+v) s-EmptyComplex.tilt x.a x.b t p s‖ ≤ 4*W*D*(‖v‖/P) := by
  let F (u : ℂ) := EmptyComplex.tilt x.a x.b t (p+u) s
  have hF : DifferentiableOn ℂ F (Metric.closedBall (0:ℂ) P) := by
    intro u hu
    apply DifferentiableAt.differentiableWithinAt
    apply AnalyticAt.differentiableAt
    have ha (d n : ℕ) (hna : x.a ≤ n) (i : ℕ) :
        ((p+u)*((n:ℂ)+i-s+1)).re < 0 := by
      have h := numerator_atom_bound (p+u) s n i (by simp : ‖(0:ℂ)‖ ≤ 0)
      have hcap := (atomBound_mono_degree (hneg u hu).le s hna 0).trans ((htail u hu).trans hW)
      have hle := h.trans ((mul_le_of_le_one_right (exp_pos _).le
        (pow_le_one₀ (exp_pos _).le
          (exp_le_one_iff.mpr (hneg u hu).le))).trans hcap)
      rw [add_zero,Complex.norm_exp,show (n:ℂ)+i+1-s=(n:ℂ)+i-s+1 by ring] at hle
      exact exp_lt_one_iff.mp (hle.trans_lt one_half_lt_one)
    exact EmptyComplex.analyticAt_tilt (analyticAt_const.add analyticAt_id) analyticAt_const
      x.a x.b t (fun i _ => ha x.a x.b x.a_le_b i) (fun i _ => ha x.b x.a le_rfl i)
  have hb (u : ℂ) (hu : u ∈ Metric.sphere (0:ℂ) P) : ‖F u‖ ≤ 2*W*D := by
    have hc := Metric.sphere_subset_closedBall hu
    refine (mixedTilt_norm_le x ht (hneg u hc) ((htail u hc).trans hW)).trans ?_
    have hn : 0 ≤ ‖p+u‖/(1-exp (p+u).re) :=
      div_nonneg (norm_nonneg _) (sub_pos.mpr (exp_lt_one_iff.mpr (hneg u hc))).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (htail u hc) (by norm_num)) (hwidth u hc)
      hn (mul_nonneg (by norm_num) hW₀)
  have h := norm_sub_countTaylor_le hP hF hb hv 0
  rw [countTaylor_zero,pow_one] at h
  simpa only [F,add_zero,show 2*(2*W*D)=4*W*D by ring] using h

end
end Foulkes.FixedScale.Transition.EmptyTaylor
