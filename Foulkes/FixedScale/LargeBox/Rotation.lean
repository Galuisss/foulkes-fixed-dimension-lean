import Foulkes.FixedScale.LargeBox.GaugeHaar

namespace Foulkes.FixedScale.LargeBox
open MeasureTheory Foulkes.Finite Finset
noncomputable section
local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

variable {k n d : ℕ} (θ : Fin k → Angle) (η : Angle) (ρ : Fin k → ℂ)

theorem rotate_fourier (x : Angle) (m : ℤ) :
    fourier m (x+η) = fourier m x * fourier m η := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem rotate_point (i : Fin k) :
    angularPoint ρ (fun i => θ i + η) i = angularPoint ρ θ i * fourier 1 η := by
  rw [angularPoint,angularPoint,rotate_fourier,mul_assoc]

theorem rotate_atom (α : InnerWeights k d) :
    complexInnerWeight (angularPoint ρ (fun i => θ i+η)) α =
    complexInnerWeight (angularPoint ρ θ) α * fourier d η := by
  simp only [complexInnerWeight,rotate_point,mul_pow,prod_mul_distrib]
  rw [prod_pow_eq_pow_sum,(mem_piAntidiag.mp α.property).1,angularMonomial_pow]

theorem rotate_euler (ψ : Angle) (τ : ℂ) :
    angularEuler (fun α : InnerWeights k d => τ * complexInnerWeight
      (angularPoint ρ (fun i => θ i+η)) α) (ψ+(-(d:ℤ)) • η) =
      angularEuler (fun α : InnerWeights k d => τ * complexInnerWeight (angularPoint ρ θ) α) ψ := by
  unfold angularEuler
  apply prod_congr rfl
  intro α _
  have he : fourier 1 ((-(d:ℤ)) • η) = fourier (-(d:ℤ)) η := by
    rw [fourier_one,fourier_apply]
  dsimp only
  rw [rotate_atom,rotate_fourier,he]
  have hh : (fourier d η:ℂ) * fourier (-(d:ℤ)) η = 1 := by rw [← fourier_add,add_neg_cancel]; simp
  congr 2
  linear_combination τ * complexInnerWeight (angularPoint ρ θ) α * fourier 1 ψ * hh

def vandermondeFactor (x : Fin k → ℂ) := ∏ i, ∏ j ∈ Ioi i, (x i-x j)

theorem rotate_vandermonde :
    vandermondeFactor (angularPoint ρ (fun i => θ i+η)) =
      vandermondeFactor (angularPoint ρ θ) * fourier (↑(∑ i, weightStaircase k i):ℤ) η := by
  have hc (i : Fin k) : (Ioi i).card = weightStaircase k i := by
    rw [Fin.card_Ioi]; unfold weightStaircase; omega
  unfold vandermondeFactor
  simp only [rotate_point,← sub_mul,prod_mul_distrib,prod_const,hc]
  rw [prod_pow_eq_pow_sum,angularMonomial_pow]

theorem rotate_character (m : Fin k → ℕ) :
    angularCharacter (fun i => -(m i:ℤ)) (fun i => θ i + η) =
    angularCharacter (fun i => -(m i:ℤ)) θ * fourier (-(↑(∑ i, m i):ℤ)) η := by
  have h (s : Finset (Fin k)) :
      (∏ i ∈ s, fourier (-(m i:ℤ)) η) = fourier (-(↑(∑ i ∈ s, m i):ℤ)) η := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,Nat.cast_add,neg_add,fourier_add]
  simp only [angularCharacter,rotate_fourier,prod_mul_distrib,h]

theorem rotate_integrand (ψ : Angle) (τ : ℂ) (l : Fin k → ℕ) (hl : ∑ i,l i = n*d) :
    eulerWeylIntegrand n d l ρ τ (fun i => θ i+η,ψ+(-(d:ℤ)) • η) =
      eulerWeylIntegrand n d l ρ τ (θ,ψ) := by
  have he : fourier (-(n:ℤ)) ((-(d:ℤ)) • η) = fourier (↑(n*d:ℕ):ℤ) η := by
    simp only [fourier_apply,← mul_smul,neg_mul_neg,Nat.cast_mul]
  unfold eulerWeylIntegrand
  dsimp only
  rw [rotate_euler,rotate_fourier,he]
  let m := fun i => l i + weightStaircase k i
  have hs : ∑ i, m i = n*d + ∑ i, weightStaircase k i := by unfold m; rw [sum_add_distrib,hl]
  have hc := rotate_character θ η m
  rw [hs] at hc
  have hw := rotate_vandermonde θ η ρ
  unfold vandermondeFactor at hw
  rw [hw,hc]
  have haux (a b c d e f g : ℂ) (h : c*e*g=1) :
      a*(b*c)*(d*e)*(f*g)=a*b*d*f := by linear_combination a*b*d*f*h
  apply haux
  rw [← fourier_add,← fourier_add,Nat.cast_add,add_neg_cancel]
  simp

theorem quotient_integral (l : Fin (k+1) → ℕ) (hl : ∑ i,l i = n*d)
    (ρ : Fin (k+1) → ℂ) (τ : ℂ)
    (hconv : ∀ α : InnerWeights (k+1) d, ‖τ‖ * (∏ i, ‖ρ i‖ ^ α.val i) < 1) :
    ∫ z, eulerWeylIntegrand n d l ρ τ z ∂eulerWeylMeasure (k+1) =
    ∫ θ, eulerWeylIntegrand n d l ρ τ (insertPhase θ) ∂angularHaar (Fin (k+1)) := by
  refine integral_quotient d _ (continuous_eulerWeylIntegrand _ _ _ _ _ hconv) ?_
  rintro ⟨θ,ψ⟩
  have he : insertPhase (quotientPhase k d (θ,ψ)) =
      (fun i => θ i + -θ 0,ψ+(-(d:ℤ)) • (-θ 0)) := by
    apply Prod.ext
    · funext i
      cases i using Fin.cases <;> simp [insertPhase,quotientPhase,sub_eq_add_neg]
    · simp [insertPhase,quotientPhase]
  rw [he,rotate_integrand θ _ ρ ψ τ l hl]

end
end Foulkes.FixedScale.LargeBox
