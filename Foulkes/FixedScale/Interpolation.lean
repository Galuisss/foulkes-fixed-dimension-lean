import Foulkes.FixedScale.GainComparison

namespace Foulkes.FixedScale
open Set Filter Topology
noncomputable section

/-- A derivative comparison on the interpolation interval. -/
private theorem endpoints {f g : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x ∧ g x ≤ 0) : f 1 ≤ f 0 := by
  have ha : AntitoneOn f (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (h x hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨hd,hle⟩ := h x (interior_subset hx)
      exact hd.deriv.trans_le hle
  exact ha (by simp) (by simp) zero_le_one

/-- Quantitative endpoint separation for the interpolated count extraction.
A uniform lower bound on the insertion and on the prefactor suffices,
regardless of how quickly the exponential changes. -/
theorem endpoint_separation {f S ω p : ℝ → ℝ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt S (-ω t) t)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (-(p t * Real.exp (S t) * ω t)) t)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ ω t) (hp : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ p t) :
    δ^2/2 * Real.exp (S 0) ≤ f 0 - f 1 := by
  have hs' : (S 1 + δ) ≤ S 0 := by
    have he := endpoints (f:=fun t => S t + δ*t) (g:=fun t => -ω t + δ) (by
      intro t ht
      refine ⟨?_,by linarith [hw t ht]⟩
      simpa [Pi.add_def] using (hs t ht).add ((hasDerivAt_id' t).const_mul δ))
    simpa using he
  have hf' := endpoints (f:=f - fun t => δ * Real.exp (S t))
      (g:=fun t => -(p t * Real.exp (S t) * ω t) - δ * (Real.exp (S t) * (-ω t))) (by
    intro t ht
    refine ⟨(hf t ht).sub ((hs t ht).exp.const_mul δ), ?_⟩
    have he := mul_le_mul_of_nonneg_right (hp t ht)
      (mul_nonneg (Real.exp_pos (S t)).le (hd.le.trans (hw t ht)))
    linarith only [he])
  simp only [Pi.sub_apply] at hf'
  have h₁ : (1 + δ)*Real.exp (S 1) ≤ Real.exp (S 0) := by
    rw [add_comm]
    exact (mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add,add_comm]; exact Real.exp_le_exp.mpr hs')
  have h₂ : δ * Real.exp (S 0) ≤ 2 * (Real.exp (S 0)-Real.exp (S 1)) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2-δ by linarith),
      mul_le_mul_of_nonneg_right hd' (mul_nonneg hd.le (Real.exp_pos (S 1)).le)]
  linarith only [hf', mul_le_mul_of_nonneg_left h₂ hd.le]

/-- Smooth estimates needed after cutting the interpolated sum below the
empty-part boundary. Both endpoint errors are relative to their own exponent. -/
structure InterpolatedCount (F Q : ℝ) where
  coeff : ℝ → ℝ
  exponent : ℝ → ℝ
  zeroColor : ℝ → ℝ
  positiveColors : ℝ → ℝ
  prefactor : ℝ → ℝ
  δ : ℝ
  positive : 0 < δ
  small : δ ≤ 1
  insertion : ∀ t ∈ Icc (0:ℝ) 1, positiveColors t + δ ≤ zeroColor t
  pref : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ prefactor t
  stationary : ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt exponent (-(zeroColor t - positiveColors t)) t
  derivative : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt coeff
    (-(prefactor t * Real.exp (exponent t) * (zeroColor t - positiveColors t))) t
  error_left : |Q - coeff 0| ≤ δ^2/8 * Real.exp (exponent 0)
  error_right : |F - coeff 1| ≤ δ^2/8 * Real.exp (exponent 1)

theorem InterpolatedCount.strict {F Q : ℝ} (p : InterpolatedCount F Q) : F < Q := by
  let ω (t : ℝ) := p.zeroColor t - p.positiveColors t
  have hw : ∀ t ∈ Icc (0:ℝ) 1, p.δ ≤ ω t :=
    fun t ht => by dsimp [ω]; linarith [p.insertion t ht]
  have he := endpoint_separation p.positive p.small p.stationary p.derivative hw p.pref
  have hd := endpoints (f:=p.exponent) (g:=fun t => -ω t)
    (fun t ht => ⟨p.stationary t ht,neg_nonpos.mpr (p.positive.le.trans (hw t ht))⟩)
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by positivity : 0 ≤ p.δ^2/8)
  linarith only [he,h,(abs_le.mp p.error_left).1,(abs_le.mp p.error_right).2,
    mul_pos (pow_pos p.positive 2) (Real.exp_pos (p.exponent 0))]

end
end Foulkes.FixedScale
