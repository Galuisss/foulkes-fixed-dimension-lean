import Foulkes.Transition.MixedSpatialLoad
import Foulkes.Transition.PerturbedSaddle

namespace Foulkes.FixedScale.Transition

open Filter Topology
open scoped NNReal
noncomputable section

/-- The reduced system after substituting the zero-color equation
`ξ = ∂ₛ L`. The chart gives the full spatial logarithms from the
retained spatial coordinates. -/
def emptyCountSaddleResidual {r l : ℕ} (x : Configuration r) (t : ℝ)
    (chart : (Fin l → ℝ) → (Fin (r+2) → ℝ)) (selected : Fin l → Fin (r+2))
    (load scale : Fin l → ℝ) (y : ℝ × (Fin l → ℝ)) : ℝ × (Fin l → ℝ) :=
  let s := x.scale*y.1
  let w := chart y.2
  let ξ := interpolatedCountTilt x.a x.b (w 0) t s
  (y.1-interpolatedCountMean x.a x.b (fun k => Real.exp (w k)) t ξ/x.scale,
    fun i => (mixedSpatialLoad x t s ξ w (selected i)-load i)/scale i)

theorem emptyCountSaddleResidual_eq_zero_iff {r l : ℕ} (x : Configuration r) (t : ℝ)
    (chart : (Fin l → ℝ) → (Fin (r+2) → ℝ)) (selected : Fin l → Fin (r+2))
    (load scale : Fin l → ℝ) (hscale : ∀ i, scale i ≠ 0) (y : ℝ × (Fin l → ℝ)) :
    let s := x.scale*y.1
    let w := chart y.2
    let ξ := interpolatedCountTilt x.a x.b (w 0) t s
    emptyCountSaddleResidual x t chart selected load scale y = 0 ↔
      s = interpolatedCountMean x.a x.b (fun k => Real.exp (w k)) t ξ ∧
      ∀ i, mixedSpatialLoad x t s ξ w (selected i) = load i := by
  simp only [emptyCountSaddleResidual,Prod.mk_eq_zero,sub_eq_zero,funext_iff,Pi.zero_apply,
    div_eq_zero_iff]
  simp only [hscale,or_false,eq_div_iff x.scale_pos.ne',mul_comm x.scale y.1]

/-- The triangular Jacobian of the limiting normalized count and
spatial equations is invertible as soon as the spatial block is. -/
def emptyCountLimitJacobian {l : ℕ} (A : (Fin l → ℝ) →L[ℝ] ℝ)
    (B : (Fin l → ℝ) ≃L[ℝ] (Fin l → ℝ)) :
    (ℝ × (Fin l → ℝ)) ≃L[ℝ] (ℝ × (Fin l → ℝ)) :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ (Fin l → ℝ)).trans
    ((B.skewProd (ContinuousLinearEquiv.refl ℝ ℝ) (-A)).trans
      (ContinuousLinearEquiv.prodComm ℝ (Fin l → ℝ) ℝ))

@[simp] theorem emptyCountLimitJacobian_apply {l : ℕ} (A : (Fin l → ℝ) →L[ℝ] ℝ)
    (B : (Fin l → ℝ) ≃L[ℝ] (Fin l → ℝ)) (y : ℝ × (Fin l → ℝ)) :
    emptyCountLimitJacobian A B y = (y.1-A y.2,B y.2) := by
  simp [emptyCountLimitJacobian,ContinuousLinearEquiv.skewProd_apply,sub_eq_add_neg]

/-- Uniform convergence of the normalized residual and its Jacobian
near a triangular limiting root yields actual mixed stationary points,
uniformly in the interpolation parameter. -/
theorem exists_emptyCountSaddles_of_jacobian {r l : ℕ} {I Θ : Type*} {f : Filter I}
    (x : I → Configuration r) (t : Θ → ℝ)
    (chart : I → (Fin l → ℝ) → (Fin (r+2) → ℝ)) (selected : Fin l → Fin (r+2))
    (load scale : I → Fin l → ℝ) (hscale : ∀ᶠ i in f, ∀ j, scale i j ≠ 0)
    (b : ℝ × (Fin l → ℝ)) (A : (Fin l → ℝ) →L[ℝ] ℝ)
    (B : (Fin l → ℝ) ≃L[ℝ] (Fin l → ℝ))
    (J : I → Θ → (ℝ × (Fin l → ℝ)) → (ℝ × (Fin l → ℝ)) →L[ℝ] (ℝ × (Fin l → ℝ)))
    {ρ : ℝ} {c : ℝ≥0} (hρ : 0 < ρ)
    (hc : (c:ℝ) < ‖((emptyCountLimitJacobian A B).symm :
      (ℝ × (Fin l → ℝ)) →L[ℝ] (ℝ × (Fin l → ℝ)))‖⁻¹)
    (hJ : ∀ᶠ i in f, ∀ θ, ∀ y ∈ Metric.closedBall b ρ,
      HasFDerivAt (emptyCountSaddleResidual (x i) (t θ) (chart i) selected (load i) (scale i)) (J i θ y) y ∧
      ‖J i θ y-(emptyCountLimitJacobian A B :
        (ℝ × (Fin l → ℝ)) →L[ℝ] (ℝ × (Fin l → ℝ)))‖ ≤ c)
    (hres : ∀ ε > (0:ℝ), ∀ᶠ i in f, ∀ θ,
      ‖emptyCountSaddleResidual (x i) (t θ) (chart i) selected (load i) (scale i) b‖ ≤ ε) :
    ∃ y : I → Θ → ℝ × (Fin l → ℝ),
      (∀ᶠ i in f, ∀ θ,
        let s := (x i).scale*(y i θ).1
        let w := chart i (y i θ).2
        let ξ := interpolatedCountTilt (x i).a (x i).b (w 0) (t θ) s
        s = interpolatedCountMean (x i).a (x i).b (fun k => Real.exp (w k)) (t θ) ξ ∧
        ∀ j, mixedSpatialLoad (x i) (t θ) s ξ w (selected j) = load i j) ∧
      (∀ ε > (0:ℝ), ∀ᶠ i in f, ∀ θ, dist (y i θ) b ≤ ε) := by
  obtain ⟨y,hy,hc⟩ := exists_uniform_saddles
    (fun i θ => emptyCountSaddleResidual (x i) (t θ) (chart i) selected (load i) (scale i))
    J (emptyCountLimitJacobian A B) b 0 hρ hc hJ (by simpa only [sub_zero] using hres)
  refine ⟨y,(hy.and hscale).mono fun i hi θ => ?_,hc⟩
  exact (emptyCountSaddleResidual_eq_zero_iff (x i) (t θ) (chart i) selected (load i) (scale i)
    hi.2 (y i θ)).1 (hi.1 θ).2

end
end Foulkes.FixedScale.Transition
