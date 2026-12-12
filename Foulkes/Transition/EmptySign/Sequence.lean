import Foulkes.Transition.EmptySign.Geometry

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Filter Topology Spatial
noncomputable section

variable {r : ℕ}

private theorem medium_colors_of_width_le (q : CaseSequence r) (w : ℕ → Fin (r+2) → ℝ)
    {C D : ℝ} (hC : 0 < C)
    (hX : Tendsto (fun t => exp (w t 0)) atTop (𝓝 1))
    (hgeo : ∀ᶠ t in atTop, Geometry (q t) (w t) C)
    (hneg : ∀ᶠ t in atTop, ∀ i, w t i < 0)
    (hB : ∀ᶠ t in atTop, colorScale (q t) ≤ D) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ t in atTop,
      1/C ≤ exp (w t 1) ∧
      ∀ i : Fin (r+1), exp (w t i.succ) ≤ ρ*exp (w t 0) := by
  let P := max 1 (C*D)
  have hP : 1 ≤ P := le_max_left _ _
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  let ρ := 1-1/(2*P)
  have hρ : 0 ≤ ρ :=
    sub_nonneg.mpr ((div_le_one (mul_pos (by norm_num) hP₀)).mpr (by linarith))
  have hρ' : ρ < 1 := sub_lt_self _ (div_pos zero_lt_one (mul_pos (by norm_num) hP₀))
  refine ⟨ρ,hρ,hρ',?_⟩
  filter_upwards [hgeo,hneg,hB,hX.eventually_const_lt hρ'] with t hg hn hB hx
  refine ⟨hg.first_lower,fun i => ?_⟩
  have hW : width (w t) i.succ ≤ P :=
    ((hg.tail_upper i).trans (mul_le_mul_of_nonneg_left hB hC.le)).trans (le_max_right _ _)
  change (slack (w t) i.succ)⁻¹ ≤ P at hW
  rw [← one_div,div_le_iff₀ (slack_pos hn i.succ)] at hW
  have hS : 1/P ≤ slack (w t) i.succ := (div_le_iff₀ hP₀).mpr (hW.trans_eq (mul_comm _ _))
  have hQ : exp (w t i.succ) ≤ 1-1/P := by
    unfold slack at hS
    linarith only [hS]
  refine hQ.trans ((show 1-1/P ≤ ρ^2 from ?_).trans ?_)
  · have hd : 2*(1/(2*P)) = 1/P := by field_simp
    unfold ρ
    nlinarith only [sq_nonneg (1/(2*P)),hd]
  · rw [sq]
    exact mul_le_mul_of_nonneg_left hx.le hρ

/-- Both size regimes have a common positive margin. The medium branch
can use a fixed margin even if the bound on the color scale varies
between subsequences. -/
theorem eventually_insertion_lower (q : CaseSequence r) (w : ℕ → Fin (r+2) → ℝ)
    (θ s ξ : ℕ → ℝ) {C c D : ℝ} (hC : 0 < C) (hc : 0 < c) (hD : 0 ≤ D)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hX : Tendsto (fun t => exp (w t 0)) atTop (𝓝 1))
    (hZ : Tendsto (fun t => exp (ξ t)) atTop (𝓝 1))
    (hcut : Tendsto (fun t => exp (w t 0)^(q t).a) atTop (𝓝 0))
    (hpoint : ∀ᶠ t in atTop, CountPoint (q t) (w t) (θ t) (s t) (ξ t))
    (hgeo : ∀ᶠ t in atTop, Geometry (q t) (w t) C)
    (hsep : ∀ᶠ t in atTop, ∀ i : Fin (r+1), w t i.succ < w t 0)
    (hlarge : ∀ᶠ t in atTop, c*colorScale (q t) ≤ -(w t 0*s t) ∧
      colorProduct (w t) ≤ D*colorScale (q t)) :
    ∀ᶠ t in atTop,
      min ((1/C)^2/2) (1/2)*scale (w t 0) (q t).a (q t).b (s t) ≤
        insertion (q t).a (q t).b (w t) (s t) (ξ t) := by
  have hcut' : Tendsto (fun t => exp (ξ t)*exp (w t 0)^((q t).a+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul,mul_zero] using hZ.mul (hcut.mul hX)
  apply eventually_of_subseq
  intro φ hφ
  rcases bounded_or_subseq_tendsto_atTop (fun t => colorScale (q (φ t))) with
    ⟨B,_,hwidth⟩|⟨ψ,hψ,hcol⟩
  · have hf := hφ.tendsto_atTop
    obtain ⟨ρ,hρ,hρ',hcolors⟩ := medium_colors_of_width_le (q ∘ φ) (w ∘ φ)
      hC (hX.comp hf) (hf.eventually hgeo) (hf.eventually (hpoint.mono fun _ ht => ht.neg)) hwidth
    have h := eventually_medium_insertion_lower (q ∘ φ) (w ∘ φ) (θ ∘ φ) (s ∘ φ) (ξ ∘ φ)
      (one_div_pos.mpr hC) hρ hρ' (ha.comp hf) (hX.comp hf) (hZ.comp hf)
      (hcut.comp hf) (hf.eventually hpoint) hcolors
    refine ⟨id,strictMono_id,?_⟩
    filter_upwards [h,hf.eventually hpoint] with t ht hp
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (scale_nonneg (hp.neg 0) _ _ _)).trans ht
  · let f := φ ∘ ψ
    have hf := (hφ.comp hψ).tendsto_atTop
    have hh : Tendsto (fun t => c^2*colorScale (q (f t))) atTop atTop :=
      hcol.const_mul_atTop (sq_pos_of_pos hc)
    refine ⟨ψ,hψ,?_⟩
    filter_upwards [hf.eventually hpoint,hf.eventually hsep,hf.eventually hlarge,
      hf.eventually (hcut'.eventually_le_const (by norm_num : (0:ℝ)<1/2)), hh.eventually_ge_atTop (4*(1+2*D))]
      with t hp hsep hl hcut hh
    have hp : CountPoint (q (f t)) (w (f t)) (θ (f t)) (s (f t)) (ξ (f t)) := hp
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (scale_nonneg (hp.neg 0) _ _ _)).trans
      (insertion_ge_half_of_large_colors (q (f t)).a_le_b (hp.neg 0) hsep
        hp.tilt hp.low hp.high hc hD (one_le_colorScale (hn (f t))) hh hl.1 hl.2 hcut)

end
end Foulkes.FixedScale.Transition.EmptySign
