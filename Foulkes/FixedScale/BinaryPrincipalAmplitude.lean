import Foulkes.FixedScale.BinaryMatchedGaussian
import Foulkes.FixedScale.BinaryZeroTilt

open Set

namespace Foulkes.FixedScale

/-- The binary Weyl amplitude is first order at the origin with
uniform relative control on a complex neighborhood. -/
theorem binaryWeylAmplitude_relative (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      ‖2*Complex.sinh (z/2)-z‖ ≤ ε*‖z‖ := by
  have hC : ContinuousAt normalizedSinh 0 := (analyticAt_normalizedSinh 0).continuousAt
  obtain ⟨r,hr,hN⟩ := Metric.continuousAt_iff.mp hC ε hε
  refine ⟨2*r,by positivity,?_⟩
  intro z hz
  have hN₁ : ‖normalizedSinh (z/2)-1‖ ≤ ε := by
    apply le_of_lt
    have hp : dist (z/2) 0 < r := by
      rw [dist_zero_right,norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith only [hz]
    simpa only [dist_eq_norm,normalizedSinh_zero] using hN hp
  have he : 2*Complex.sinh (z/2)-z = z*(normalizedSinh (z/2)-1) := by
    by_cases hz₀ : z = 0
    · simp [hz₀]
    rw [normalizedSinh,ite_eq_right (div_ne_zero hz₀ (by norm_num))]
    field_simp
  rw [he,norm_mul,mul_comm ε]
  exact mul_le_mul_of_nonneg_left hN₁ (norm_nonneg z)

private theorem binaryGaussian_phase_cancel (β θ u V : ℝ) :
    Complex.exp (((θ*u : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))*
      Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ) =
      (Real.exp (-(u*β)-(θ^2*V/2)) : ℂ) := by
  rw [← Complex.exp_add,Complex.ofReal_exp]
  congr 1
  unfold binaryVerticalPoint
  push_cast
  ring

/-- At a positive saddle, the linear phase cancels before taking the
real part; the leading binary Weyl amplitude is exactly the real tilt. -/
theorem binaryPositiveSaddle_amplitude_error {β θ u V N E S : ℝ} {Δ : ℂ}
    (hβ : 0 ≤ β) (hN : 0 ≤ N) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hΔ : ‖Δ-(N : ℂ)*Complex.exp (((θ*u : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))‖ ≤
      N*Real.exp (-(θ^2*V/2))*E)
    (hW : ‖2*Complex.sinh (binaryVerticalPoint β θ/2)-binaryVerticalPoint β θ‖ ≤
      S*‖binaryVerticalPoint β θ‖) :
    |(2*Complex.sinh (binaryVerticalPoint β θ/2)*Δ*Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ)).re-
        N*β*Real.exp (-(u*β)-(θ^2*V/2))| ≤
      N*Real.exp (-(u*β)-(θ^2*V/2))*(E*(1+S)+S)*(β+|θ|) := by
  let z := binaryVerticalPoint β θ
  let W := 2*Complex.sinh (z/2)
  let G := Complex.exp (((θ*u : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))
  let P := Complex.exp (-(u : ℂ)*z)
  let r := Real.exp (-(u*β)-(θ^2*V/2))
  have hR : 0 < r := Real.exp_pos _
  have hphase : G*P = (r : ℂ) := binaryGaussian_phase_cancel β θ u V
  have hz : z.re = β := by simp [z,binaryVerticalPoint,Complex.mul_re]
  have hP : ‖P‖ = Real.exp (-(u*β)) := by
    unfold P
    rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,hz,neg_zero,zero_mul,sub_zero,neg_mul]
  have hr : r = Real.exp (-(u*β))*Real.exp (-(θ^2*V/2)) := by
    unfold r
    rw [sub_eq_add_neg,Real.exp_add]
  have hzn : ‖z‖ ≤ β+|θ| := by
    unfold z binaryVerticalPoint
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hβ]
  have hWn : ‖W‖ ≤ (1+S)*‖z‖ := by
    have h := norm_add_le (W-z) z
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add hW le_rfl).trans_eq (by ring))
  have hLeading : (z*(N : ℂ)*(r : ℂ)).re = N*β*r := by
    simp only [Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.ofReal_im,hz,mul_zero,sub_zero]
    ring
  have herror : W*Δ*P-z*(N : ℂ)*(r : ℂ) =
      W*(Δ-(N : ℂ)*G)*P+(W-z)*(N : ℂ)*(r : ℂ) := by
    rw [← hphase]
    ring
  change |(W*Δ*P).re-N*β*r| ≤ _
  rw [← hLeading,← Complex.sub_re,herror]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  simp only [norm_mul,hP,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN,abs_of_nonneg hR.le]
  calc
    _ ≤ (((1+S)*‖z‖)*(N*Real.exp (-(θ^2*V/2))*E))*Real.exp (-(u*β))+
        ((S*‖z‖)*N)*r := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul hWn hΔ (norm_nonneg _) (by positivity)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hN) hR.le
    _ = N*r*(E*(1+S)+S)*‖z‖ := by rw [hr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hzn (by positivity)

/-- At zero tilt the real amplitude is the sine-sine product. Its
quadratic bound retains the frequency factor throughout the error. -/
theorem binaryZeroSaddle_amplitude_error {θ u V N E S : ℝ} {Δ : ℂ}
    (hu : 0 ≤ u) (hN : 0 ≤ N) (hS : 0 ≤ S) (hReal : Δ.im = 0)
    (hΔ : ‖Δ-((N*Real.exp (-(V*θ^2/2)) : ℝ) : ℂ)‖ ≤ N*Real.exp (-(V*θ^2/2))*E)
    (hW : ‖2*Complex.sinh (binaryVerticalPoint 0 θ/2)-binaryVerticalPoint 0 θ‖ ≤
      S*‖binaryVerticalPoint 0 θ‖) :
    |(2*Complex.sinh (binaryVerticalPoint 0 θ/2)*Δ*Complex.exp (-(u : ℂ)*binaryVerticalPoint 0 θ)).re-
        N*(θ*Real.sin (u*θ)*Real.exp (-(V*θ^2/2)))| ≤
      N*(E+S)*u*θ^2*Real.exp (-(V*θ^2/2)) := by
  let G := Real.exp (-(V*θ^2/2))
  have hG : 0 < G := Real.exp_pos _
  have hz : binaryVerticalPoint 0 θ = (θ : ℂ)*Complex.I := by simp [binaryVerticalPoint]
  have hzn : ‖binaryVerticalPoint 0 θ‖ = |θ| := by
    rw [hz,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hSine : |2*Real.sin (θ/2)-θ| ≤ S*|θ| := by
    have hz' : binaryVerticalPoint 0 θ/2 = ((θ/2 : ℝ) : ℂ)*Complex.I := by
      rw [hz]
      push_cast
      ring
    have he : 2*Complex.sinh (binaryVerticalPoint 0 θ/2)-binaryVerticalPoint 0 θ =
        (((2*Real.sin (θ/2)-θ : ℝ) : ℂ))*Complex.I := by
      rw [hz',hz,Complex.sinh_mul_I,← Complex.ofReal_sin]
      push_cast
      ring
    rw [he,hzn,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hW
    exact hW
  have hΔ' : |Δ.re-N*G| ≤ N*G*E := by
    have h := Complex.abs_re_le_norm (Δ-((N*G : ℝ) : ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    exact h.trans hΔ
  let T := 2*Real.sin (θ/2)*Real.sin (u*θ)
  let W := θ*Real.sin (u*θ)
  have hT : |T| ≤ u*θ^2 := by
    simpa only [T,abs_of_nonneg hu] using binaryZeroTilt_sine_amplitude_bound u θ
  have hV : |T-W| ≤ S*u*θ^2 := by
    have he : T-W = (2*Real.sin (θ/2)-θ)*Real.sin (u*θ) := by unfold T W; ring
    rw [he,abs_mul]
    have hsin : |Real.sin (u*θ)| ≤ u*|θ| := by
      simpa only [abs_mul,abs_of_nonneg hu] using (Real.abs_sin_le_abs : |Real.sin (u*θ)| ≤ |u*θ|)
    refine (mul_le_mul hSine hsin (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← sq_abs θ]
    ring
  rw [binaryZeroTilt_sine_amplitude hReal]
  change |T*Δ.re-N*(W*G)| ≤ _
  have he : T*Δ.re-N*(W*G) = T*(Δ.re-N*G)+(T-W)*(N*G) := by ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul T (Δ.re-N*G),abs_mul (T-W) (N*G),abs_of_nonneg (mul_nonneg hN hG.le)]
  calc
    _ ≤ (u*θ^2)*(N*G*E)+(S*u*θ^2)*(N*G) :=
      add_le_add (mul_le_mul hT hΔ' (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right hV (by positivity))
    _ = _ := by unfold G; ring

end Foulkes.FixedScale
