import Foulkes.Transition.MixedCountTails

namespace Foulkes.FixedScale.Transition

open Finset Real Set
open scoped BigOperators
noncomputable section

/-- A small logarithmic tilt preserves a uniform fraction of the count
pole distance, and the tilted variance is bounded by the center's mean. -/
theorem positiveCountVariance_le_center_mean {r d : ℕ} (u : Fin (r+2) → ℝ)
    (hu : ∀ i, 0 ≤ u i) {ξ τ δ : ℝ} (hδ : 0 < δ)
    (htilt : exp (|τ|) ≤ 1+δ/2)
    (hbase : ∀ i : PositiveAlphabet r d, exp ξ*positiveWeight u i ≤ 1-δ)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (∀ i : PositiveAlphabet r d, exp (ξ+τ*y)*positiveWeight u i < 1) ∧
    positiveCountVariance d u (ξ+τ*y) ≤
      (4*exp (|τ|)/δ)*positiveCountMean d u ξ := by
  let q (i : PositiveAlphabet r d) := exp ξ*positiveWeight u i
  let Q (i : PositiveAlphabet r d) := exp (ξ+τ*y)*positiveWeight u i
  have hq (i : PositiveAlphabet r d) : 0 ≤ q i :=
    mul_nonneg (exp_pos _).le (prod_nonneg fun k _ => pow_nonneg (hu k) _)
  have e (i : PositiveAlphabet r d) : Q i = exp (τ*y)*q i := by
    simp only [Q,q,exp_add]
    ring
  have hphase : τ*y ≤ |τ| := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self τ) hy.1).trans
      (mul_le_of_le_one_right (abs_nonneg τ) hy.2)
  have hQ (i : PositiveAlphabet r d) : Q i ≤ exp (|τ|)*q i := by
    rw [e]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hphase) (hq i)
  have hhalf (i : PositiveAlphabet r d) : (1-q i)/2 ≤ 1-Q i := by
    have h₀ := (hQ i).trans (mul_le_mul_of_nonneg_right htilt (hq i))
    have h₁ : δ/2*q i ≤ δ/2 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [hbase i,hδ])
    linarith only [h₀,h₁,hbase i]
  have hdist (i : PositiveAlphabet r d) : δ ≤ 1-q i := by
    linarith only [hbase i]
  have hqdist (i : PositiveAlphabet r d) : 0 < (1-q i)/2 :=
    half_pos (hδ.trans_le (hdist i))
  refine ⟨fun i => sub_pos.mp ((hqdist i).trans_le (hhalf i)),?_⟩
  have hvar : positiveCountVariance d u (ξ+τ*y) ≤ 4*exp (|τ|)*positiveCountVariance d u ξ := by
    rw [positiveCountVariance,positiveCountVariance,mul_sum]
    apply sum_le_sum
    intro i _
    change Q i/(1-Q i)^2 ≤ 4*exp (|τ|)*(q i/(1-q i)^2)
    have hden := pow_le_pow_left₀ (hqdist i).le (hhalf i) 2
    calc
      _ ≤ (exp (|τ|)*q i)/((1-q i)/2)^2 :=
        div_le_div₀ (mul_nonneg (exp_pos _).le (hq i)) (hQ i) (pow_pos (hqdist i) _) hden
      _ = _ := by rw [div_pow,div_div_eq_mul_div]; ring
  exact hvar.trans ((mul_le_mul_of_nonneg_left
    (positiveCountVariance_le_mean_div d u ξ hu hδ hbase) (by positivity)).trans_eq (by ring))

/-- Count tails of the complete mixed interpolation at its stationary
count, with a quadratic cost controlled by the center and pole distance. -/
theorem sum_norm_mixedTerms_stationary_pole_le {r : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℂ) {v t s τ m δ : ℝ}
    (hv : v < 0) (hu : ‖u 0‖ = exp v) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ x.a ∧ j ≤ x.b ∧ τ*m ≤ τ*j)
    (hstationary : interpolatedCountMean x.a x.b (fun k => ‖u k‖) t
      (interpolatedCountTilt x.a x.b v t s) = s)
    (hδ : 0 < δ) (htilt : exp (|τ|) ≤ 1+δ/2)
    (h₀ : ∀ i : PositiveAlphabet r x.a,
      exp (interpolatedCountTilt x.a x.b v t s)*positiveWeight (fun k => ‖u k‖) i ≤ 1-δ)
    (h₁ : ∀ i : PositiveAlphabet r x.b,
      exp (interpolatedCountTilt x.a x.b v t s)*positiveWeight (fun k => ‖u k‖) i ≤ 1-δ) :
    let ξ := interpolatedCountTilt x.a x.b v t s
    (∑ j ∈ S, ‖CountCurve.axisMixValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u
        (CountCurve.mixedColorCoeff x j t)‖) ≤
      exp (mixedAxisPressure x v t s-s*ξ + mixedColorPressure x t (fun k => ‖u k‖) ξ -
        τ*(m-s)+τ^2*(4*exp (|τ|)/δ)*s) := by
  dsimp only
  let ξ := interpolatedCountTilt x.a x.b v t s
  let ρ := fun k => ‖u k‖
  let V (d : ℕ) := (4*exp (|τ|)/δ)*positiveCountMean d ρ ξ
  have hV {d : ℕ} (hd : ∀ i : PositiveAlphabet r d, exp ξ*positiveWeight ρ i ≤ 1-δ)
      (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :=
    positiveCountVariance_le_center_mean ρ (fun _ => norm_nonneg _) hδ htilt hd hy
  refine (sum_norm_mixedTerms_stationary_le (V₀:=V x.a) (V₁:=V x.b) x u hv hu ht ht' hsa hsb
    S hS hstationary (fun y hy => (hV h₀ y hy).1) (fun y hy => (hV h₁ y hy).1)
    (fun y hy => (hV h₀ y hy).2) (fun y hy => (hV h₁ y hy).2)).trans_eq ?_
  congr 1
  have he : (1-t)*V x.a+t*V x.b = (4*exp (|τ|)/δ)*s := by
    obtain h := congrArg ((4*exp (|τ|)/δ)*·) hstationary
    simp only [interpolatedCountMean] at h
    dsimp only [V]
    linarith only [h]
  rw [he,mul_assoc (τ^2)]

end
end Foulkes.FixedScale.Transition
