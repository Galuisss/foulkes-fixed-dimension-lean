import Foulkes.FixedScale.LargeBox.Boundary

namespace Foulkes.FixedScale
open Real Filter Topology LargeBox
noncomputable section
variable {r : ℕ}

/-- In the color regime the pressure already gives a strict gain of
order b-a. At asymptotically equal orders the remaining log ratio should
tend to zero. -/
def Color.DiagonalLimit (r : ℕ) : Prop :=
  ∀ C ε : ℝ, 1 < C → 0 < ε → ∀ s : CaseSequence r,
    Tendsto (fun t => (s t).a) atTop atTop →
    (∀ᶠ t in atTop, (s t).a < (s t).b) →
    (∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a) →
    (∀ᶠ t in atTop, ε*((s t).a:ℝ)*(s t).b ≤ (s t).m ∧ ε*(s t).a ≤ (s t).k) →
    UpperBound (fun t => (s t).k) (fun t => (s t).a) →
    Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1) →
    Tendsto (fun t => log (src (s t)).mass - log (tgt (s t)).mass) atTop (𝓝 0)

structure EulerBounds (r : ℕ) : Prop where
  boundary : BoundaryLimit r
  diagonal : Color.DiagonalLimit r

theorem EulerBounds.large (h : EulerBounds r) : LargeBox.IntegralLimit r :=
  large_of_boundary h.boundary

theorem EulerBounds.color (h : EulerBounds r) : Color.IntegralLimit r := by
  intro C ε hC hε s ha hlt hb hm hk
  obtain ⟨D,hDp,hD⟩ := hk
  have hr : ∀ᶠ t in atTop, (src (s t)).Regular (Saddle.colorScale r C D ε) ∧
      (tgt (s t)).Regular (Saddle.colorScale r C D ε) := by
    filter_upwards [ha.eventually (eventually_ge_atTop (r+3)),hb,hm,hD] with t h₁ h₂ h₃ h₄
    exact ⟨(src _).regular_color hC hε h₁ (le_mul_of_one_le_left (s t).a_pos.le hC.le) h₂ h₃.1 h₃.2 h₄,
      (tgt _).regular_color hC hε h₁ h₂ h₂ h₃.1 h₃.2 h₄⟩
  obtain ⟨φ,hφ,⟨p⟩⟩ := joint_of_boundary h.boundary ha hC hb hr
  refine ⟨φ,hφ,p,?_⟩
  intro ψ hψ hratio
  have ht := (hφ.comp hψ).tendsto_atTop
  have hz := h.diagonal C ε hC hε (s ∘ φ ∘ ψ) (ha.comp ht) (ht.eventually hlt)
    (ht.eventually hb) (ht.eventually hm) ⟨D,hDp,ht.eventually hD⟩ hratio
  have he : Tendsto (p.paired.error ∘ ψ) atTop (𝓝 0) := by
    refine hz.congr' ?_
    filter_upwards [hψ.tendsto_atTop.eventually p.paired.logs] with n hn
    have hh := hn.2.2
    simp only [Pi.zero_apply,sub_self,zero_sub] at hh
    simp only [Function.comp_apply]
    linarith only [hh]
  have heq : log p.c - log p.d = 0 := tendsto_nhds_unique
    (p.paired.limit.comp hψ.tendsto_atTop) he
  have he' := congrArg exp (sub_eq_zero.mp heq)
  simpa only [exp_log p.hc,exp_log p.hd] using he'

end
end Foulkes.FixedScale
