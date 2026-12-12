import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

namespace Foulkes.FixedScale.Transition

open Filter Set Topology
open scoped NNReal
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniformly close Jacobian and a small residual give a unique root
on the original ball, with displacement linear in the residual. -/
theorem existsUnique_near_saddle {f : E → F} {J : E → E →L[ℝ] F}
    (L : E ≃L[ℝ] F) (b : E) (target : F) {ρ : ℝ} {c : ℝ≥0}
    (hc : (c:ℝ) < ‖(L.symm : F →L[ℝ] E)‖⁻¹)
    (hJ : ∀ x ∈ Metric.closedBall b ρ, HasFDerivAt f (J x) x)
    (hclose : ∀ x ∈ Metric.closedBall b ρ, ‖J x-(L : E →L[ℝ] F)‖ ≤ c)
    (hresidual : ‖f b-target‖ ≤ (‖(L.symm : F →L[ℝ] E)‖⁻¹-c)*ρ) :
    ∃ x, x ∈ Metric.closedBall b ρ ∧ f x = target ∧
      ‖x-b‖ ≤ ‖f b-target‖/(‖(L.symm : F →L[ℝ] E)‖⁻¹-c) ∧
      ∀ y ∈ Metric.closedBall b ρ, f y = target → y = x := by
  let S := Metric.closedBall b ρ
  have happ : ApproximatesLinearOn f (L : E →L[ℝ] F) S c := by
    intro x hx y hy
    have hd (z : E) (hz : z ∈ S) :
        HasFDerivWithinAt (fun w => f w-L w) (J z-(L : E →L[ℝ] F)) S z :=
      ((hJ z hz).sub (L : E →L[ℝ] F).hasFDerivAt).hasFDerivWithinAt
    have h := (convex_closedBall b ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hclose hy hx
    rw [map_sub]
    convert h using 2
    abel
  let q := ‖(L.symm : F →L[ℝ] E)‖⁻¹-c
  have hq : 0 < q := sub_pos.mpr hc
  let δ := ‖f b-target‖/q
  have hδ : 0 ≤ δ := div_nonneg (norm_nonneg _) hq.le
  have hδρ : δ ≤ ρ := (div_le_iff₀ hq).mpr (hresidual.trans_eq (mul_comm q ρ))
  have hsub := Metric.closedBall_subset_closedBall (x:=b) hδρ
  have himage := happ.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse hδ hsub
  have htarget : target ∈ Metric.closedBall (f b)
      (((L.toNonlinearRightInverse.nnnorm:ℝ)⁻¹-c)*δ) := by
    rw [Metric.mem_closedBall,dist_eq_norm']
    change ‖f b-target‖ ≤ q*δ
    dsimp only [δ]
    rw [mul_comm q,div_mul_cancel₀ _ hq.ne']
  obtain ⟨x,hx,he⟩ := himage htarget
  have hxin : x ∈ S := hsub hx
  have hinj := happ.injOn (Or.inr (show c < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹ by exact_mod_cast hc))
  exact ⟨x,hxin,he,by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx,
    fun y hy hye => hinj hy hxin (hye.trans he.symm)⟩

/-- Uniform control of the Jacobian and center residual gives roots
converging uniformly to the limiting saddle, including when an
auxiliary interpolation parameter ranges over an arbitrary type. -/
theorem exists_uniform_saddles {I Θ : Type*} {l : Filter I} (f : I → Θ → E → F)
    (J : I → Θ → E → E →L[ℝ] F) (L : E ≃L[ℝ] F) (b : E) (target : F)
    {ρ : ℝ} {c : ℝ≥0} (hρ : 0 < ρ)
    (hc : (c:ℝ) < ‖(L.symm : F →L[ℝ] E)‖⁻¹)
    (hJ : ∀ᶠ i in l, ∀ θ, ∀ x ∈ Metric.closedBall b ρ, HasFDerivAt (f i θ) (J i θ x) x ∧
      ‖J i θ x-(L : E →L[ℝ] F)‖ ≤ c)
    (hres : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ θ, ‖f i θ b-target‖ ≤ ε) :
    ∃ z : I → Θ → E,
      (∀ᶠ i in l, ∀ θ, z i θ ∈ Metric.closedBall b ρ ∧ f i θ (z i θ) = target) ∧
      (∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ θ, dist (z i θ) b ≤ ε) := by
  classical
  let q := ‖(L.symm : F →L[ℝ] E)‖⁻¹-c
  have hq : 0 < q := sub_pos.mpr hc
  have hroots : ∀ᶠ i in l, ∀ θ, ∃ x, x ∈ Metric.closedBall b ρ ∧ f i θ x = target ∧
      ‖x-b‖ ≤ ‖f i θ b-target‖/q := by
    filter_upwards [hJ,hres (q*ρ) (mul_pos hq hρ)] with i hd hr
    intro θ
    obtain ⟨x,hx,he,hh,_⟩ := existsUnique_near_saddle L b target hc
      (fun x hx => (hd θ x hx).1) (fun x hx => (hd θ x hx).2) (hr θ)
    exact ⟨x,hx,he,hh⟩
  let z (i : I) (θ : Θ) := if h : ∃ x, x ∈ Metric.closedBall b ρ ∧ f i θ x = target ∧
      ‖x-b‖ ≤ ‖f i θ b-target‖/q then Classical.choose h else b
  have hz : ∀ᶠ i in l, ∀ θ, z i θ ∈ Metric.closedBall b ρ ∧ f i θ (z i θ) = target ∧
      ‖z i θ-b‖ ≤ ‖f i θ b-target‖/q := by
    exact hroots.mono fun i hi θ => by simpa only [z,dite_eq_left (hi θ)] using Classical.choose_spec (hi θ)
  refine ⟨z,hz.mono (fun i hi θ => ⟨(hi θ).1,(hi θ).2.1⟩),?_⟩
  intro ε hε
  filter_upwards [hz,hres (ε*q) (mul_pos hε hq)] with i hi hr
  intro θ
  rw [dist_eq_norm]
  exact (hi θ).2.2.trans ((div_le_iff₀ hq).mpr (hr θ))

/-- The same quantitative root argument applies to moving reference
saddles, with radii and invertible linearizations that may vary. -/
theorem exists_saddles_near_moving_reference {I Θ : Type*} {l : Filter I}
    (f : I → Θ → E → F) (J : I → Θ → E → E →L[ℝ] F)
    (L : I → Θ → E ≃L[ℝ] F) (b : I → Θ → E) (target : I → Θ → F)
    (ρ : I → Θ → ℝ) (c : I → Θ → ℝ≥0)
    (h : ∀ᶠ i in l, ∀ θ,
      let U := ‖((L i θ).symm : F →L[ℝ] E)‖⁻¹
      (c i θ:ℝ) < U ∧
      (∀ x ∈ Metric.closedBall (b i θ) (ρ i θ), HasFDerivAt (f i θ) (J i θ x) x ∧
        ‖J i θ x-(L i θ : E →L[ℝ] F)‖ ≤ c i θ) ∧
      ‖f i θ (b i θ)-target i θ‖ ≤ (U-c i θ)*ρ i θ) :
    ∃ z : I → Θ → E, ∀ᶠ i in l, ∀ θ,
      z i θ ∈ Metric.closedBall (b i θ) (ρ i θ) ∧ f i θ (z i θ) = target i θ ∧
      ‖z i θ-b i θ‖ ≤ ‖f i θ (b i θ)-target i θ‖ /
        (‖((L i θ).symm : F →L[ℝ] E)‖⁻¹-c i θ) := by
  classical
  have hroots : ∀ᶠ i in l, ∀ θ, ∃ x, x ∈ Metric.closedBall (b i θ) (ρ i θ) ∧
      f i θ x = target i θ ∧ ‖x-b i θ‖ ≤ ‖f i θ (b i θ)-target i θ‖ /
        (‖((L i θ).symm : F →L[ℝ] E)‖⁻¹-c i θ) := h.mono fun i hi θ => by
    obtain ⟨z,hz,hf,hr,_⟩ := existsUnique_near_saddle (L i θ) (b i θ) (target i θ)
      (hi θ).1 (fun x hx => ((hi θ).2.1 x hx).1) (fun x hx => ((hi θ).2.1 x hx).2) (hi θ).2.2
    exact ⟨z,hz,hf,hr⟩
  let z (i : I) (θ : Θ) := if he : ∃ x, x ∈ Metric.closedBall (b i θ) (ρ i θ) ∧
      f i θ x = target i θ ∧ ‖x-b i θ‖ ≤ ‖f i θ (b i θ)-target i θ‖ /
        (‖((L i θ).symm : F →L[ℝ] E)‖⁻¹-c i θ) then Classical.choose he else b i θ
  exact ⟨z,hroots.mono fun i hi θ => by simpa only [z,dite_eq_left (hi θ)] using Classical.choose_spec (hi θ)⟩

end
end Foulkes.FixedScale.Transition
