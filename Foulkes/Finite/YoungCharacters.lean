import Foulkes.Finite.CharacterContingencyCounts

namespace OAI.Problem346.FiniteCharacter
noncomputable section
open scoped BigOperators Classical
open Foulkes.Finite

/-- Bilinearity in the first character argument. -/
theorem characterPairing_sum_left {G : Type*} [Group G] [Fintype G]
    {A : Type*} [Fintype A] (χ : A → G → ℂ) (c : A → ℂ) (ψ : G → ℂ) :
    characterPairing (fun g => ∑ a, c a * χ a g) ψ =
      ∑ a, c a * characterPairing (χ a) ψ := by
  unfold characterPairing
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro g hg
  ring

/-- Every nonnegative Jacobi--Trudi content has the original total degree. -/
theorem jacobiTrudiContent_sum_toNat {n : ℕ} (lam : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (hpos : ∀ h, 0 ≤ jacobiTrudiContent lam σ h) :
    (∑ h, (jacobiTrudiContent lam σ h).toNat) = ∑ h, lam h := by
  have hInt : (∑ h, ((jacobiTrudiContent lam σ h).toNat : ℤ)) =
      ∑ h, (lam h : ℤ) := by
    simp only [Int.toNat_of_nonneg (hpos _)]
    simp only [jacobiTrudiContent, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (σ : Fin n ≃ Fin n) (fun h : Fin n => (h.val : ℤ))]
    ring
  exact_mod_cast hInt

theorem jacobiTrudiYoungCharacter_pairing_eq_signedContingency
    (I : Type) [Fintype I] (n : ℕ) (lam mu : Fin n → ℕ)
    (hlam : (∑ h, lam h) = Fintype.card I) :
    characterPairing (jacobiTrudiYoungCharacter I lam) (jacobiTrudiYoungCharacter I mu) =
      (youngJacobiTrudiContingency n (Fintype.card I) lam mu : ℂ) := by
  unfold jacobiTrudiYoungCharacter
  rw [characterPairing_sum_left]
  simp_rw [characterPairing_sum, Finset.mul_sum]
  unfold youngJacobiTrudiContingency
  push_cast
  apply Finset.sum_congr rfl
  intro σ hσ
  apply Finset.sum_congr rfl
  intro τ hτ
  by_cases hLam : ∀ h, 0 ≤ jacobiTrudiContent lam σ h
  · by_cases hMu : ∀ h, 0 ≤ jacobiTrudiContent mu τ h
    · rw [young_characterPairing_eq_executable_contingency n (Fintype.card I) _ _
        ((jacobiTrudiContent_sum_toNat lam σ hLam).trans hlam) rfl]
      simp only [jacobiTrudiContent, youngJacobiTrudiContent] at hLam hMu ⊢
      simp [hLam, hMu, mul_assoc]
    · simp only [jacobiTrudiContent, youngJacobiTrudiContent] at hLam hMu ⊢
      simp [hLam, hMu]
  · simp only [jacobiTrudiContent, youngJacobiTrudiContent] at hLam ⊢
    simp [hLam]

/-- Actual trace-character orthogonality of the signed Young constructions. -/
theorem jacobiTrudiYoungCharacter_orthogonality
    (I : Type) [Fintype I] (n : ℕ) (lam mu : Fin n → ℕ)
    (hlam : Antitone lam) (hmu : Antitone mu)
    (hdegLam : (∑ h, lam h) = Fintype.card I)
    (hdegMu : (∑ h, mu h) = Fintype.card I) :
    characterPairing (jacobiTrudiYoungCharacter I lam) (jacobiTrudiYoungCharacter I mu) =
      if lam = mu then 1 else 0 := by
  rw [jacobiTrudiYoungCharacter_pairing_eq_signedContingency I n lam mu hdegLam,
    youngJacobiTrudiContingency_eq_delta n _ lam mu hlam hmu hdegMu]
  split_ifs <;> simp

/-- The genuine signed Young character has norm one. -/
theorem jacobiTrudiYoungCharacter_norm_one
    (I : Type) [Fintype I] (n : ℕ) (lam : Fin n → ℕ)
    (hlam : Antitone lam) (hdeg : (∑ h, lam h) = Fintype.card I) :
    characterPairing (jacobiTrudiYoungCharacter I lam) (jacobiTrudiYoungCharacter I lam) = 1 := by
  simpa using jacobiTrudiYoungCharacter_orthogonality I n lam lam hlam hlam hdeg hdeg

end
end OAI.Problem346.FiniteCharacter
