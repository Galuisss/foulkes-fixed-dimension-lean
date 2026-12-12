import Foulkes.Transition.EmptyComplex.Equations
import Mathlib.Analysis.SpecificLimits.Basic

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Finset Real
open scoped BigOperators Classical
noncomputable section

/-- The usual radial majorant for one geometric logarithmic derivative. -/
theorem norm_geometricMean_le {q : ℂ} {Q : ℝ} (hQ : Q < 1) (hq : ‖q‖ ≤ Q) :
    ‖q/(1-q)‖ ≤ Q/(1-Q) := by
  have h := norm_sub_norm_le (1:ℂ) q
  rw [norm_one] at h
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hq) hq (sub_pos.mpr hQ) (by linarith only [h,hq])

/-- The axis numerator retains its negative real log-radius uniformly in the
complex count ball, with geometric decay in the numerator index. -/
theorem axisArgument_re_le {v s : ℂ} {γ s₀ D g : ℝ} {n : ℕ} (i : ℕ)
    (hv : ‖v+(γ:ℂ)‖ ≤ γ/4) (hs : ‖s-(s₀:ℂ)‖ ≤ D)
    (hD : D ≤ g) (hg : 0 < g) (hgap : g+D ≤ (n:ℝ)-s₀) :
    (v*((n:ℂ)+i-s+1)).re ≤ -γ/2*(g+i+1) := by
  have hγ : 0 ≤ γ := by linarith only [norm_nonneg (v+(γ:ℂ)),hv]
  have hvr := (Complex.re_le_norm (v+(γ:ℂ))).trans hv
  have hvi := (Complex.abs_im_le_norm (v+(γ:ℂ))).trans hv
  have hsr := (Complex.re_le_norm (s-(s₀:ℂ))).trans hs
  have hsi := (Complex.abs_im_le_norm (s-(s₀:ℂ))).trans hs
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,add_zero,sub_zero] at hvr hvi hsr hsi
  have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  have hm : g+i+1 ≤ (n:ℝ)+i-s.re+1 := by linarith only [hgap,hsr]
  have hm' : 0 ≤ (n:ℝ)+i-s.re+1 := by linarith only [hm,hg,hi]
  have hv' : v.re ≤ -3*γ/4 := by linarith only [hvr]
  have him : v.im*s.im ≤ γ/4*((n:ℝ)+i-s.re+1) := by
    calc
      _ ≤ |v.im*s.im| := le_abs_self _
      _ = |v.im| * |s.im| := abs_mul _ _
      _ ≤ γ/4*((n:ℝ)+i-s.re+1) :=
        mul_le_mul hvi (by linarith only [hsi,hD,hm,hi]) (abs_nonneg _) (by positivity)
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.natCast_re,Complex.natCast_im,Complex.one_re,Complex.one_im,
    add_zero,zero_sub,mul_neg,sub_neg_eq_add]
  have hre := mul_le_mul_of_nonneg_right hv' hm'
  have hlast := mul_le_mul_of_nonpos_left hm (show -γ/2 ≤ 0 by linarith only [hγ])
  linarith only [hre,him,hlast]

private theorem norm_axisTilt_le (d n : ℕ) {v s : ℂ} {γ s₀ D g : ℝ}
    (hγ : 0 < γ) (hv : ‖v+(γ:ℂ)‖ ≤ γ/4) (hs : ‖s-(s₀:ℂ)‖ ≤ D)
    (hD : D ≤ g) (hg : 0 < g) (hgap : g+D ≤ (n:ℝ)-s₀)
    (hsmall : exp (-γ/2*g) ≤ 1/2) :
    ‖complexAxisTilt d n v s‖ ≤ 5*exp (-γ/2*g) := by
  let Q := exp (-γ/2)
  let T := exp (-γ/2*g)
  have hQ₀ : 0 < Q := exp_pos _
  have hQ : Q < 1 := exp_lt_one_iff.mpr (by linarith only [hγ])
  have hT : 0 < T := exp_pos _
  have hv' : ‖v‖ ≤ 5*γ/4 := by
    calc
      _ = ‖(v+(γ:ℂ))-(γ:ℂ)‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖v+(γ:ℂ)‖+‖(γ:ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hγ]; linarith only [hv]
  have hterm (i : ℕ) :
      let q := Complex.exp (v*((n:ℂ)+i-s+1))
      ‖q/(1-q)‖ ≤ 2*T*Q^(i+1) := by
    dsimp only
    have he : exp (-γ/2*(g+(i:ℝ)+1)) = T*Q^(i+1) := by
      rw [show -γ/2*(g+(i:ℝ)+1) = -γ/2*g+((i+1:ℕ):ℝ)*(-γ/2) by push_cast; ring,
        exp_add,exp_nat_mul]
    have hq : ‖Complex.exp (v*((n:ℂ)+i-s+1))‖ ≤ T*Q^(i+1) := by
      rw [Complex.norm_exp,← he]
      exact exp_le_exp.mpr (axisArgument_re_le i hv hs hD hg hgap)
    have hi := pow_le_one₀ hQ₀.le hQ.le (n:=i+1)
    have hq' : T*Q^(i+1) ≤ 1/2 := by
      exact (mul_le_of_le_one_right hT.le hi).trans hsmall
    refine (norm_geometricMean_le (by linarith only [hq'] : T*Q^(i+1) < 1) hq).trans ?_
    rw [div_le_iff₀ (by linarith only [hq'] : 0 < 1-T*Q^(i+1))]
    have hn : 0 ≤ T*Q^(i+1) := by positivity
    nlinarith only [mul_nonneg hn (show 0 ≤ 1-2*(T*Q^(i+1)) by linarith only [hq'])]
  have hgeom : (∑ i ∈ range d, Q^i) ≤ (1-Q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hQ₀.le hQ]
    exact (summable_geometric_of_lt_one hQ₀.le hQ).sum_le_tsum _ (fun i _ => by positivity)
  have hγQ : γ*Q/(1-Q) ≤ 2 := by
    have h := add_one_le_exp (γ/2)
    have hm := mul_le_mul_of_nonneg_right h hQ₀.le
    have he : exp (γ/2)*Q = 1 := by rw [← exp_add]; simp; ring
    rw [he] at hm
    apply (div_le_iff₀ (sub_pos.mpr hQ)).mpr
    nlinarith only [hm]
  calc
    ‖complexAxisTilt d n v s‖ = ‖v‖*‖∑ i ∈ range d, Complex.exp (v*((n:ℂ)+i-s+1)) /
        (1-Complex.exp (v*((n:ℂ)+i-s+1)))‖ := by rw [complexAxisTilt,norm_mul]; rfl
    _ ≤ (5*γ/4)*(∑ i ∈ range d, 2*T*Q^(i+1)) := by
      apply mul_le_mul hv' ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hterm i))
      · exact norm_nonneg _
      · positivity
    _ = (5*γ/4)*(2*T*Q*(∑ i ∈ range d, Q^i)) := by
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    _ ≤ (5*γ/4)*(2*T*Q*(1-Q)⁻¹) := by gcongr
    _ = (5*T/2)*(γ*Q/(1-Q)) := by rw [div_eq_mul_inv]; ring
    _ ≤ 5*exp (-γ/2*g) := by linarith only [mul_le_mul_of_nonneg_left hγQ (show 0 ≤ 5*T/2 by positivity)]

/-- Both numerator tilts are exponentially small throughout the count ball. -/
theorem norm_tilt_le {a b : ℕ} {t γ s₀ D g : ℝ} {v s : ℂ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hγ : 0 < γ) (hv : ‖v+(γ:ℂ)‖ ≤ γ/4)
    (hs : ‖s-(s₀:ℂ)‖ ≤ D) (hD : D ≤ g) (hg : 0 < g)
    (ha : g+D ≤ (a:ℝ)-s₀) (hb : g+D ≤ (b:ℝ)-s₀) (hsmall : exp (-γ/2*g) ≤ 1/2) :
    ‖tilt a b t v s‖ ≤ 5*exp (-γ/2*g) := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
  have ha' := mul_le_mul_of_nonneg_left (norm_axisTilt_le a b hγ hv hs hD hg hb hsmall)
    (sub_nonneg.mpr ht')
  have hb' := mul_le_mul_of_nonneg_left (norm_axisTilt_le b a hγ hv hs hD hg ha hsmall) ht
  linarith only [ha',hb']

end
end Foulkes.FixedScale.Transition.EmptyComplex
