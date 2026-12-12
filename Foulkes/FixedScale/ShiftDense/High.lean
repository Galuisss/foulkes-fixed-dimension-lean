import Foulkes.FixedScale.ShiftDense.HighTilt
import Foulkes.FixedScale.ShiftDense.HighUpper
import Foulkes.FixedScale.ShiftSparse.Local
import Foulkes.Parts.ShiftComparison

namespace Foulkes.FixedScale.ShiftDense

open Filter Topology Real Parts Spatial Foulkes.Finite
noncomputable section

variable {r : ℕ}

theorem HighCountSaddles.denseEstimate {x : ℕ → Configuration r}
    (p : HighCountSaddles x) (localCount : ShiftSparse.LocalCountInput r)
    (ha : Tendsto (fun t => (x t).a) atTop atTop)
    (hx : ∀ᶠ t in atTop, (x t).Legal)
    (hLayer : ∀ᶠ t in atTop,
      layer (x t) ((x t).a+1) (fun i => (x t).rows i.succ) ≤ targetLayers (x t) (x t).a) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, Nonempty (DenseEstimate (x t) C c) := by
  let μ (t : ℕ) (i : Fin (r+2)) := (x t).rows i.succ
  let E (t : ℕ) := objective (parts (r+2) (p.s t).d 2) (p.s t).u (p.s t).w (p.s t).z.v -
    (p.s t).u*(p.s t).n
  have hwidth : Tendsto (fun t => width (p.s t).z.v 0*log ((p.s t).d:ℝ)/((p.s t).d:ℝ)) atTop (𝓝 0) :=
    p.width_small.congr' (p.data.mono fun t ht => (congrArg
      (fun n : ℕ => width (p.s t).z.v 0*log (n:ℝ)/(n:ℝ)) ht.1).symm)
  obtain ⟨C₀,h₀⟩ := localCount x μ p.s p.M
    (p.data.mono fun _ ht => ⟨ht.1,ht.2.2⟩) ha p.regime p.count hwidth p.row_small
  obtain ⟨K,hK,hgain⟩ := p.gain
  have hPole : ∀ᶠ t in atTop, 1/((x t).a:ℝ)^1 ≤ -(p.s t).u := by simpa only [pow_one] using p.pole
  obtain ⟨C₁,c,hc,h₁⟩ := eventually_sourceShells_le x p.s ha hx p.data (p.count.neg rfl)
    hPole p.width_small hK hgain
  refine ⟨max C₀ C₁,c,hc,?_⟩
  filter_upwards [h₀,h₁,p.data,hLayer] with t hl hu ht hlayer
  refine ⟨⟨E t,?_,?_⟩⟩
  · have hLayer' : layer (x t) (p.s t).n (μ t) ≤ targetLayers (x t) (x t).a := by
      rw [ht.2.1]
      exact hlayer
    exact (exp_le_exp.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (x t).log_a_pos.le) (E t))).trans
        (hl.trans hLayer')
  · intro j hj hj'
    exact (hu j hj hj').trans (exp_le_exp.mpr (sub_le_sub_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (x t).log_a_pos.le)) _))

/-- Dense high-count comparison from the adaptive initial tilt and the
finite local coefficient lower bound. -/
theorem dense_high_count {x : ℕ → Configuration r} (base : ℕ → Sample r) (R : ℕ → ℝ)
    (localCount : ShiftSparse.LocalCountInput r)
    (ha : Tendsto (fun t => (x t).a) atTop atTop)
    (hx : ∀ᶠ t in atTop, (x t).Legal)
    (hdata : ∀ᶠ t in atTop, (base t).d = (x t).a ∧
      (base t).L = youngShifted (fun i => (x t).rows i.succ))
    (hrow : Tendsto (fun t => (base t).w 0) atTop atTop)
    (hrowSmall : Tendsto (fun t => (base t).w 0/((x t).a:ℝ)^2) atTop (𝓝 0))
    (hR : ∀ᶠ t in atTop, Scale (base t).w (R t)) {C K : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hRupper : ∀ᶠ t in atTop, R t ≤ C*(x t).a)
    (hA : Tendsto (fun t => headScale (base t) (R t)*log ((x t).a:ℝ)/((x t).a:ℝ)) atTop (𝓝 0))
    (hbase : ∀ᶠ t in atTop, (base t).u = -(log ((x t).a:ℝ)/headScale (base t) (R t)))
    (hbaseSmall : Tendsto (fun t => log ((x t).a:ℝ)/headScale (base t) (R t)) atTop (𝓝 0))
    (hmean : ∀ᶠ t in atTop, ((x t).a:ℝ)+1 ≤ (base t).z.countMean)
    (hGain : ∀ᶠ t in atTop, (x t).hScale ≤ K*(((x t).a:ℝ)/headScale (base t) (R t)))
    (hLayer : ∀ᶠ t in atTop,
      layer (x t) ((x t).a+1) (fun i => (x t).rows i.succ) ≤ targetLayers (x t) (x t).a) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, Nonempty (DenseEstimate (x t) C c) := by
  obtain ⟨p⟩ := high_count_saddles x base R ha hdata hrow hrowSmall hR hC hK hRupper
    hA hbase hbaseSmall hmean hGain
  exact p.denseEstimate localCount ha hx hLayer

end
end Foulkes.FixedScale.ShiftDense
