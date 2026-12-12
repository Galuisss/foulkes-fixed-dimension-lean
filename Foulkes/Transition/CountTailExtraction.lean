import Foulkes.Transition.CountTails
import Foulkes.FixedScale.FourierInversion

namespace Foulkes.FixedScale.Transition

open Finset Real MeasureTheory Set Foulkes.Finite
open scoped BigOperators
noncomputable section

private def extractExponent {r : ℕ} (x : Configuration r) : Fin (r+2) →₀ ℕ :=
  stripExponent (fun i => x.rows i.succ + weightStaircase (r+2) i)

/-- An absolute bound for the Weyl factor on the first-row spatial torus. -/
def tailWeylBound {r : ℕ} (u : Fin (r+2) → ℝ) : ℝ :=
  (∏ i, (1+u i)) * ∏ i, ∏ j ∈ Ioi i, (u i+u j)

private theorem angularPoint_norm_real {ι : Type*} (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (α : ι → Angle) (i : ι) :
    ‖angularPoint (fun i => (u i:ℂ)) α i‖ = u i := by
  simp [angularPoint,Circle.norm_coe,Complex.norm_real,abs_of_nonneg (hu i)]

private theorem extract_mul_radius_le_of_bound {r : ℕ} (x : Configuration r)
    (P : CountCurve.R r) (u : Fin (r+2) → ℝ) (hu : ∀ i, 0 ≤ u i) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ α : Fin (r+2) → Angle,
      ‖P.eval₂ Complex.ofRealHom (angularPoint (fun i => (u i:ℂ)) α)‖ ≤ B) :
    |CountCurve.extract x P| * (∏ i, u i^extractExponent x i) ≤ B * tailWeylBound u := by
  let D : MvPolynomial (Fin (r+2)) ℤ := ∏ i, (1-MvPolynomial.X i)
  let A := stripAlternant (weightStaircase (r+2))
  let Q := CountCurve.realMap r D * P * CountCurve.realMap r A
  let ρ (i : Fin (r+2)) : ℂ := u i
  let S := extractExponent x
  have hQ : Q.coeff S = CountCurve.extract x P := rfl
  have hnorm α (i : Fin (r+2)) : ‖angularPoint ρ α i‖ = u i := angularPoint_norm_real u hu α i
  have hf (α : Fin (r+2) → Angle) :
      ‖angularCharacter (fun i => -(S i:ℤ)) α‖ = 1 := by
    simp [angularCharacter,norm_prod,Circle.norm_coe]
  have hInt := integral_eval₂_angularPoint_mul_character Complex.ofRealHom Q ρ S
  have hE (α : Fin (r+2) → Angle) (L : MvPolynomial (Fin (r+2)) ℤ) :
      (CountCurve.realMap r L).eval₂ Complex.ofRealHom (angularPoint ρ α) =
        L.eval₂ (Int.castRingHom ℂ) (angularPoint ρ α) := by
    rw [CountCurve.realMap,MvPolynomial.eval₂_map]
    congr 1
  let : Fact (0 < (2:ℝ)*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  let : IsProbabilityMeasure (angularHaar (Fin (r+2))) := by
    unfold angularHaar
    infer_instance
  have hBound α :
      ‖Q.eval₂ Complex.ofRealHom (angularPoint ρ α) *
          angularCharacter (fun i => -(S i:ℤ)) α‖ ≤ B * tailWeylBound u := by
    dsimp only [Q]
    rw [norm_mul,hf,mul_one,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_mul,hE,hE,
      eval₂_weylAlternant_eq_vandermonde]
    rw [show D.eval₂ (Int.castRingHom ℂ) (angularPoint ρ α) =
        ∏ i, (1-angularPoint ρ α i) by simp [D,MvPolynomial.eval₂_prod]]
    simp only [norm_mul,norm_prod]
    have hD : (∏ i, ‖1-angularPoint ρ α i‖) ≤ ∏ i, (1+u i) := by
      apply prod_le_prod₀ (fun i _ => norm_nonneg _)
      intro i _
      simpa only [norm_one, hnorm] using norm_sub_le (1:ℂ) (angularPoint ρ α i)
    have hA : (∏ i, ∏ j ∈ Ioi i, ‖angularPoint ρ α i-angularPoint ρ α j‖) ≤
          ∏ i, ∏ j ∈ Ioi i, (u i+u j) := by
      apply prod_le_prod₀ (fun i _ => prod_nonneg (fun j _ => norm_nonneg _))
      intro i _
      apply prod_le_prod₀ (fun j _ => norm_nonneg _)
      intro j _
      simpa only [hnorm] using norm_sub_le (angularPoint ρ α i) (angularPoint ρ α j)
    unfold tailWeylBound
    rw [← mul_assoc, mul_comm B]
    have hD0 : 0 ≤ ∏ i, (1+u i) := prod_nonneg (fun i _ => by linarith [hu i])
    exact mul_le_mul (mul_le_mul hD (h α) (norm_nonneg _) hD0) hA
      (prod_nonneg (fun i _ => prod_nonneg (fun j _ => norm_nonneg _))) (mul_nonneg hD0 hB)
  have hb := norm_integral_le_of_norm_le_const (μ:=angularHaar (Fin (r+2))) (ae_of_all _ hBound)
  rw [hInt, hQ, probReal_univ, mul_one] at hb
  change ‖(CountCurve.extract x P : ℂ) * ∏ i, ρ i^S i‖ ≤ _ at hb
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_prod,norm_pow,ρ,abs_of_nonneg (hu _),S] using hb

/-- Exponential tilt bound for the actual endpoint remainder after Weyl
extraction, with all polynomial and radius factors explicit. -/
theorem remainder_countTail_bound {r n d J : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℝ) (hu : ∀ i, 0 ≤ u i) {v s τ : ℝ}
    (hv : v < 0) (h0 : u 0 = exp v) (hs : s < (n:ℝ)+1) (hτ : 0 ≤ τ)
    (hconv : ∀ i : PositiveAlphabet r d,
      exp (axisCountDeriv v d n s + τ) * positiveWeight u i < 1) :
    |CountCurve.remainder x n d J| * (∏ i, u i^(x.rows i.succ + weightStaircase (r+2) i)) ≤
      (n-J:ℕ) * exp (axisLogReal v d n s - s*axisCountDeriv v d n s +
        positiveCountPressure d u (axisCountDeriv v d n s + τ) - τ*(J+1)) *
        tailWeylBound u := by
  unfold CountCurve.remainder
  simpa only [extractExponent, stripExponent_apply] using
    (extract_mul_radius_le_of_bound x _ u hu _ (by positivity) (fun α => by
      let z := angularPoint (fun i => (u i:ℂ)) α
      have hzu : (fun i => ‖z i‖) = u := funext (angularPoint_norm_real u hu α)
      have hz : ‖z 0‖ = exp v := (congrFun hzu 0).trans h0
      have hconv' : ∀ i : PositiveAlphabet r d,
          exp (axisCountDeriv v d n s + τ) * positiveWeight (fun k => ‖z k‖) i < 1 := by
        rwa [hzu]
      change ‖(MvPolynomial.eval₂Hom Complex.ofRealHom z) _‖ ≤ _
      simpa only [hzu] using countTail_eval_bound (n:=n) (J:=J) z hv hz hs hτ hconv'))

end
end Foulkes.FixedScale.Transition
