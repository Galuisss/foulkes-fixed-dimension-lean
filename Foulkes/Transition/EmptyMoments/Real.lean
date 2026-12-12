import Foulkes.Transition.EmptyMoments.Phase

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Real EmptyCenter Complex CountCurve

noncomputable section
variable {r : ℕ}

/-- At the real center, the normalized derivatives are the actual
centered count coefficients summed at the prescribed complex spatial point. -/
theorem iteratedDeriv_center_eq_tsum (q : Configuration r) (t s : ℝ) (ξ : ℂ) (p : Fin (r+2) → ℂ)
    {R : ℝ} (hR : 0 < R) (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R) (k : ℕ) :
    iteratedDeriv k (fun w ↦ Complex.exp (center q t (s:ℂ) ξ p w)) 0 =
      Complex.exp (-pressure q t ξ p)*∑' j, ((Complex.exp ξ)^j*
        MvPolynomial.eval₂Hom Complex.ofRealHom (radii p) (mixedColorCoeff q j t))*((j:ℂ)-s)^k := by
  let F (w : ℂ) := Complex.exp (-(s:ℂ)*w)*Complex.exp (complexMixedColorPressure q t (radii p)
    (Complex.exp ξ*Complex.exp w))
  have hF : (fun w ↦ Complex.exp (center q t (s:ℂ) ξ p w)) =
      (fun w ↦ Complex.exp (-pressure q t ξ p)*F w) := by
    funext w
    unfold center F
    rw [sub_eq_add_neg,sub_eq_add_neg,Complex.exp_add,Complex.exp_add]
    unfold pressure
    rw [Complex.exp_add ξ w]
    rw [show -((s:ℂ)*w) = -(s:ℂ)*w by ring]
    ring
  rw [hF]
  change iteratedDeriv k (fun w ↦ Complex.exp (-pressure q t ξ p)*F w) 0 = _
  rw [iteratedDeriv_const_mul_field]
  exact congrArg (Complex.exp (-pressure q t ξ p)*·)
    (iteratedDeriv_mixedColorMoments q (radii p) (Complex.exp ξ) t s R hR ha hb k)

/-- The normalized derivatives with the color insertion use the actual
count coefficients of the differentiated mixed Euler product. -/
theorem iteratedDeriv_center_shell_eq_tsum (q : Configuration r) (t s : ℝ) (ξ : ℂ) (p : Fin (r+2) → ℂ)
    {R : ℝ} (hR : 0 < R) (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R) (k : ℕ) :
    iteratedDeriv k (fun w ↦ Complex.exp (center q t (s:ℂ) ξ p w)*shell q (ξ+w) p) 0 =
      Complex.exp (-pressure q t ξ p)*∑' j, ((Complex.exp ξ)^j*
        MvPolynomial.eval₂Hom Complex.ofRealHom (radii p) (mixedColorDerivative q j t))*((j:ℂ)-s)^k := by
  let F (w : ℂ) := Complex.exp (-(s:ℂ)*w)*(Complex.exp (complexMixedColorPressure q t (radii p)
    (Complex.exp ξ*Complex.exp w))*(complexPositiveCountPressure q.b (radii p) (Complex.exp ξ*Complex.exp w)-
      complexPositiveCountPressure q.a (radii p) (Complex.exp ξ*Complex.exp w)))
  have hF : (fun w ↦ Complex.exp (center q t (s:ℂ) ξ p w)*shell q (ξ+w) p) =
      (fun w ↦ Complex.exp (-pressure q t ξ p)*F w) := by
    funext w
    unfold center shell F
    rw [sub_eq_add_neg,sub_eq_add_neg,Complex.exp_add,Complex.exp_add]
    unfold pressure
    rw [Complex.exp_add ξ w]
    rw [show -((s:ℂ)*w) = -(s:ℂ)*w by ring]
    ring
  rw [hF]
  change iteratedDeriv k (fun w ↦ Complex.exp (-pressure q t ξ p)*F w) 0 = _
  rw [iteratedDeriv_const_mul_field]
  exact congrArg (Complex.exp (-pressure q t ξ p)*·)
    (iteratedDeriv_mixedColorInsertionMoments q (radii p) (Complex.exp ξ) t s R hR ha hb k)

end
end Foulkes.FixedScale.Transition.EmptyMoments
