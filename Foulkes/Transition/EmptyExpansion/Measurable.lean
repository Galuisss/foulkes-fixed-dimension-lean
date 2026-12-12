import Foulkes.Transition.EmptyExpansion.Analytic
import Foulkes.FixedScale.Spatial.Domination

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Spatial EmptyCenter
noncomputable section

variable {r : ℕ}

private theorem continuous_move_base (ν : Fin (r+2) → ℝ) :
    Continuous (fun φ : Fin (r+2) → ℝ => move (base ν) φ) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))

/-- At a real count the pure imaginary phase preserves the real parts of
the axial and colored logarithmic activities for every phase vector. -/
theorem continuous_correction_real_phase (q : Configuration r) (t s₀ ξ₀ : ℝ)
    (ν : Fin (r+2) → ℝ) (hν₀ : ν 0 < 0) (hs : s₀ < (q.a:ℝ)+1)
    (hColor : ColorAdmissible q (base ν) (ξ₀:ℂ)) (k : ℕ) :
    Continuous (fun φ : Fin (r+2) → ℝ => correction q t (s₀:ℂ) (ξ₀:ℂ) (move (base ν) φ) k) := by
  apply continuous_iff_continuousAt.mpr
  intro φ
  let p := move (base ν) φ
  have hP : (p 0).re = ν 0 := by simp [p,move,base,phase,Complex.mul_re]
  have hRe : (p 0*((q.a:ℂ)+1-(s₀:ℂ))).re = ν 0*((q.a:ℝ)+1-s₀) := by
    simp only [Complex.mul_re,Complex.sub_re,Complex.add_re,Complex.natCast_re,Complex.one_re,
      Complex.ofReal_re,Complex.sub_im,Complex.add_im,Complex.natCast_im,Complex.one_im,
      Complex.ofReal_im,add_zero,sub_zero,mul_zero,hP]
  have hA : AxisAdmissible q (p 0) (s₀:ℂ) := AxisAdmissible.of_first (hP ▸ hν₀)
    (hRe ▸ mul_neg_of_neg_of_pos hν₀ (sub_pos.mpr hs))
  have h := analyticAt_correction q t k (u:=p) analyticAt_id
    (analyticAt_const (v:=(s₀:ℂ))) (analyticAt_const (v:=(ξ₀:ℂ))) hA
    ((colorAdmissible_move_iff φ).mpr hColor)
  exact h.continuousAt.comp (continuous_move_base ν).continuousAt

/-- The Taylor correction on the real spatial contour is measurable in the
normalized Fourier variables. -/
theorem measurable_correction_of_colorAdmissible (q : Configuration r) (x : Sample r)
    (t s₀ ξ₀ : ℝ) (ν : Fin (r+2) → ℝ) (hν₀ : ν 0 < 0) (hs : s₀ < (q.a:ℝ)+1)
    (hColor : ColorAdmissible q (base ν) (ξ₀:ℂ)) (k : ℕ) :
    Measurable (fun V : LargeBox.Phases r => correction q t (s₀:ℂ) (ξ₀:ℂ)
      (move (base ν) (x.phi false V)) k) :=
  ((continuous_correction_real_phase q t s₀ ξ₀ ν hν₀ hs hColor k).comp (x.phi_continuous false)).measurable

theorem measurable_correction (q : Configuration r) (x : Sample r) (t s₀ ξ₀ : ℝ)
    (ν : Fin (r+2) → ℝ) (hν : ∀ i, ν i < 0) (hs : s₀ < (q.a:ℝ)+1) (hξ : ξ₀ ≤ 0) (k : ℕ) :
    Measurable (fun V : LargeBox.Phases r => correction q t (s₀:ℂ) (ξ₀:ℂ)
      (move (base ν) (x.phi false V)) k) := by
  have h {d : ℕ} (i : PositiveAlphabet r d) : ((ξ₀:ℂ)+spatialLog i (base ν)).re < 0 := by
    rw [spatialLog_base,← Complex.ofReal_add,Complex.ofReal_re]
    exact add_neg_of_nonpos_of_neg hξ (positiveSpatialLog_neg ν hν i)
  exact measurable_correction_of_colorAdmissible q x t s₀ ξ₀ ν (hν 0) hs ⟨h,h⟩ k

end
end Foulkes.FixedScale.Transition.EmptyExpansion
