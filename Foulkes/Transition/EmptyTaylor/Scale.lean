import Foulkes.Transition.EmptyTaylor.Axis
import Foulkes.Transition.EmptySign.Basic
import Foulkes.Transition.Box.CountAxis

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Finset Real
noncomputable section

theorem head_near_bounds {p : ℂ} {ν A C : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hν₀ : 1/(C*A) ≤ -ν) (hν₁ : -ν ≤ C/A) (hν₂ : -ν ≤ 1)
    (hnear : ‖p-(ν:ℂ)‖ ≤ -ν/2) :
    p.re ≤ ν/2 ∧ p.re < 0 ∧ ‖p‖ ≤ 2*C/A ∧
      1/(4*C*A) ≤ 1-exp p.re ∧ ‖p‖/(1-exp p.re) ≤ 8*C^2 := by
  have hν : ν < 0 := by linarith only [(div_pos zero_lt_one (mul_pos hC hA)).trans_le hν₀]
  have hre := (le_abs_self (p-(ν:ℂ)).re).trans (Complex.abs_re_le_norm (p-(ν:ℂ)))
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  have hp₀ : p.re ≤ ν/2 := by linarith only [hre,hnear]
  have hp : p.re < 0 := hp₀.trans_lt (by linarith only [hν])
  have hnorm := norm_add_le (p-(ν:ℂ)) (ν:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hν] at hnorm
  have hn : ‖p‖ ≤ 2*C/A := by
    rw [mul_div_assoc]
    linarith only [hnorm,hnear,hν₁,hν]
  have hz : 0 < -ν/2 := by linarith only [hν]
  have hgap := Box.countPole_ge_ratio hz
  change (-ν/2)/(1+(-ν/2)) ≤ 1-exp (-(-ν/2)) at hgap
  have hhalf : (-ν)/4 ≤ 1-exp p.re := by
    have hh := div_le_div_of_nonneg_left hz.le (by positivity : 0 < 1+(-ν/2))
      (show 1+(-ν/2) ≤ 2 by linarith only [hν₂])
    have hy := sub_le_sub_left (exp_le_exp.mpr hp₀) 1
    rw [show -(-ν/2) = ν/2 by ring] at hgap
    exact (show (-ν)/4 ≤ _ from hh.trans_eq' (by ring)).trans (hgap.trans hy)
  have hL : 1/(4*C*A) ≤ 1-exp p.re := by
    have hh : 1/(4*C*A) ≤ (-ν)/4 := by
      have h := div_le_div_of_nonneg_right hν₀ (by norm_num : (0:ℝ) ≤ 4)
      convert h using 1
      field_simp
    exact hh.trans hhalf
  refine ⟨hp₀,hp,hn,hL,?_⟩
  refine (div_le_div₀ (by positivity) hn (by positivity) hL).trans_eq ?_
  field_simp
  ring

/-- An exponent shift bounded by one in the spatial cap and by a
fixed number of head widths in the count preserves the real atom scale. -/
theorem atomBound_le_of_near {p s : ℂ} {ν s₀ A C κ R : ℝ} {n b : ℕ}
    (hA : 0 < A) (hC : 0 < C) (_hκ : 0 ≤ κ) (hR : 0 ≤ R) (hRA : R ≤ A)
    (hs₀ : 0 ≤ s₀) (hsn : s₀ ≤ (n:ℝ)+1) (hnb : n ≤ b)
    (hp : ‖p-(ν:ℂ)‖ ≤ 1/((b:ℝ)+2))
    (hp' : ‖p‖ ≤ 2*C/A) (hs : ‖s-(s₀:ℂ)‖ ≤ κ*A) :
    atomBound p s n R ≤ exp (1+2*C*(κ+1))*exp (ν*((n:ℝ)+1-s₀)) := by
  rw [atomBound,← exp_add]
  apply exp_le_exp.mpr
  rw [show p*((n:ℂ)+1-s) = (ν:ℂ)*((n:ℂ)+1-(s₀:ℂ)) +
      (p-(ν:ℂ))*((n:ℂ)+1-(s₀:ℂ))-p*(s-(s₀:ℂ)) by ring,
    Complex.sub_re,Complex.add_re]
  have he : (n:ℂ)+1-(s₀:ℂ) = (((n:ℝ)+1-s₀:ℝ):ℂ) := by push_cast; rfl
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re]
  have hsp := (Complex.re_le_norm ((p-(ν:ℂ))*(((n:ℝ)+1-s₀:ℝ):ℂ)))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hsn)] at hsp
  have hn : (n:ℝ)+1-s₀ ≤ (b:ℝ)+2 := by
    have hh : (n:ℝ) ≤ b := by exact_mod_cast hnb
    linarith only [hh,hs₀]
  have hsp' := (mul_le_mul hp hn (sub_nonneg.mpr hsn) (by positivity : 0 ≤ 1/((b:ℝ)+2)))
  rw [one_div,inv_mul_cancel₀ (by positivity : (b:ℝ)+2 ≠ 0)] at hsp'
  have hc := (neg_le_abs (p*(s-(s₀:ℂ))).re).trans (Complex.abs_re_le_norm (p*(s-(s₀:ℂ))))
  rw [norm_mul] at hc
  have ht := mul_le_mul hp' hs (norm_nonneg _) (by positivity : 0 ≤ 2*C/A)
  have hr := mul_le_mul hp' hRA hR (by positivity : 0 ≤ 2*C/A)
  have htc : (2*C/A)*(κ*A) = 2*C*κ := by field_simp
  have hrc : (2*C/A)*A = 2*C := div_mul_cancel₀ _ hA.ne'
  linarith only [hsp,hsp',hc,ht,hr,htc,hrc]

private theorem geometric_half_le {ν : ℝ} (hν : ν < 0) (g : ℕ) :
    (∑ i ∈ range g, exp (ν/2)^i) ≤ 2*∑ i ∈ range g, exp ν^i := by
  let q := exp (ν/2)
  have hq : 0 < q := exp_pos _
  have hq' : q < 1 := exp_lt_one_iff.mpr (by linarith only [hν])
  have hsq : exp ν = q^2 := by unfold q; rw [pow_two,← exp_add]; congr 1; ring
  have h := geom_sum_mul_neg q g
  have h' := geom_sum_mul_neg (q^2) g
  rw [← pow_mul, mul_comm 2, pow_mul] at h'
  have hg : 0 ≤ 1-q^g := sub_nonneg.mpr (pow_le_one₀ hq.le hq'.le)
  have hg' : 0 ≤ q^g := pow_nonneg hq.le _
  have hsum : 0 ≤ ∑ i ∈ range g, q^i := sum_nonneg fun _ _ => by positivity
  have he : (∑ i ∈ range g, q^i)*(1-q^2) ≤ 2*(∑ i ∈ range g, (q^2)^i)*(1-q^2) := by
    rw [show (∑ i ∈ range g, q^i)*(1-q^2) = ((∑ i ∈ range g, q^i)*(1-q))*(1+q) by ring,
      mul_assoc 2,h,h']
    have hp := mul_le_mul_of_nonneg_left (show 1+q ≤ 2*(1+q^g) by linarith only [hq',hg']) hg
    nlinarith only [hp]
  rw [hsq]
  exact le_of_mul_le_mul_right he (sub_pos.mpr (pow_lt_one₀ hq.le hq' (by decide : (2:ℕ) ≠ 0)))

theorem axisDifference_scale_bound {r : ℕ} (x : Configuration r) {p s : ℂ}
    {ν s₀ R B : ℝ} (hν : ν < 0) (hp : p.re ≤ ν/2)
    (h₀ : atomBound p 0 x.a 0 ≤ 1/2) (h₁ : atomBound p s x.a R ≤ 1/2)
    (hB : atomBound p 0 x.a 0+atomBound p s x.a R ≤ 2*B*exp (ν*((x.a:ℝ)+1-s₀))) :
    DifferentiableOn ℂ (fun u => axisDifference x p (s+u)) (Metric.closedBall 0 R) ∧
    ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖axisDifference x p (s+u)‖ ≤ 6*B*EmptySign.scale ν x.a x.b s₀ := by
  have hp' : p.re < 0 := hp.trans_lt (by linarith only [hν])
  obtain ⟨hh,hM⟩ := axisDifference_disk_bound x hp' h₀ h₁
  let g := x.b-x.a
  have hGeom : (∑ i ∈ range g, exp p.re^i) ≤ 2*∑ i ∈ range g, exp ν^i := by
    refine (sum_le_sum (g:=fun i => exp (ν/2)^i) fun i _ =>
      pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hp) i).trans (geometric_half_le hν g)
  have hGeom' : (∑ i ∈ range g, exp ν^i) = (1-exp ν^g)/(1-exp ν) :=
    (eq_div_iff (sub_pos.mpr (exp_lt_one_iff.mpr hν)).ne').mpr (geom_sum_mul_neg _ _)
  refine ⟨hh,fun u hu => (hM u hu).trans ?_⟩
  have hP : 0 ≤ (3/2)*(atomBound p 0 x.a 0+atomBound p s x.a R) := by unfold atomBound; positivity
  have hpow : 0 ≤ 2*∑ i ∈ range g, exp ν^i := mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => by positivity)
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) hGeom
    (sum_nonneg fun _ _ => by positivity) (hP.trans (mul_le_mul_of_nonneg_left hB (by norm_num)))
  refine hm.trans_eq ?_
  rw [hGeom',EmptySign.scale]
  unfold g
  rw [show (x.a:ℝ)+1-s₀ = (x.a:ℝ)-s₀+1 by ring]
  ring

end
end Foulkes.FixedScale.Transition.EmptyTaylor
