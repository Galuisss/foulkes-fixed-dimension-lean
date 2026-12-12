import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Foulkes.FixedScale.Transition

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variation of a stationary value when the two pressures are blended
in the interpolation parameter. The cost includes the count tilt and
the spatial extraction exponents. -/
theorem stationaryBlend_hasDerivAt (P₀ P₁ cost : E → ℝ) (point : ℝ → E) (θ : ℝ)
    {D₀ D₁ Dcost : E →L[ℝ] ℝ} {velocity : E}
    (h₀ : HasFDerivAt P₀ D₀ (point θ)) (h₁ : HasFDerivAt P₁ D₁ (point θ))
    (hc : HasFDerivAt cost Dcost (point θ)) (hp : HasDerivAt point velocity θ)
    (stationary : (1-θ) • D₀ + θ • D₁ = Dcost) :
    HasDerivAt (fun t => (1-t)*P₀ (point t) + t*P₁ (point t) - cost (point t))
      (P₁ (point θ)-P₀ (point θ)) θ := by
  have hθ : HasDerivAt (fun t : ℝ => t) 1 θ := hasDerivAt_id θ
  have hθ' : HasDerivAt (fun t : ℝ => 1-t) (-1) θ := HasDerivAt.const_sub 1 hθ
  have h₀' := h₀.comp_hasDerivAt θ hp
  have h₁' := h₁.comp_hasDerivAt θ hp
  have hc' := hc.comp_hasDerivAt θ hp
  have h := HasDerivAt.sub (HasDerivAt.add (hθ'.mul h₀') (hθ.mul h₁')) hc'
  have hstat := congrArg (fun D : E →L[ℝ] ℝ => D velocity) stationary
  simp only [add_apply,smul_apply,smul_eq_mul] at hstat
  have hd : -1*P₀ (point θ)+(1-θ)*D₀ velocity + (1*P₁ (point θ)+θ*D₁ velocity)-Dcost velocity =
      P₁ (point θ)-P₀ (point θ) := by linarith only [hstat]
  rw [← hd]
  exact h

end
end Foulkes.FixedScale.Transition
