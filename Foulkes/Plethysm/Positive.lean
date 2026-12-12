import Foulkes.Plethysm.Cauchy
import Foulkes.Parts.RepresentationWeights

namespace Foulkes.FixedScale.Plethysm
open scoped BigOperators Classical
open OAI.Problem346.FiniteCharacter Foulkes.Finite Finset MvPolynomial Representation Parts
noncomputable section
variable {r s m v : ℕ}

theorem cast_coeff (ρ : Fin s → ℕ) (hm : ∑ i, ρ i = m) (k : Fin r → ℕ) :
    (((rectangularCauchyCoefficient (innerWeight r v) (youngShifted ρ)).coeff (stripExponent k)):ℂ) =
      characterPairing (fun g => jacobiTrudiYoungCharacter (Fin m) ρ (outer m v g))
        (fun g => (youngPermutationRep (Grid m v) (Fin r) k).character (inner m v g)) := by
  have hdeg : (∑ i, youngShifted ρ i) = m + ∑ i,weightStaircase s i := by
    simp only [youngShifted,sum_add_distrib,hm]
  rw [← coeff_cauchyPairAlternant_rectangular_ring _ _ hdeg]
  unfold stripAlternant jacobiTrudiYoungCharacter
  rw [characterPairing_sum_left]
  simp only [map_sum,map_monomial,mul_sum,coeff_sum,Int.cast_sum]
  apply sum_congr rfl
  intro σ _
  rw [coeff_mul_monomial',pairing_eq_coeff]
  have hcond : stripExponent (fun i => weightStaircase s (σ i)) ≤ stripExponent (youngShifted ρ) ↔
      ∀ i, 0 ≤ jacobiTrudiContent ρ σ i := by
    change (∀ i, stripExponent (fun j => weightStaircase s (σ j)) i ≤
      stripExponent (youngShifted ρ) i) ↔ _
    simp only [stripExponent_apply]
    apply forall_congr'
    intro i
    have hi := i.isLt
    have hs := (σ i).isLt
    unfold weightStaircase youngShifted jacobiTrudiContent
    unfold weightStaircase
    omega
  have hdiff : stripExponent (youngShifted ρ) - stripExponent (fun i => weightStaircase s (σ i)) =
      stripExponent (fun i => (jacobiTrudiContent ρ σ i).toNat) := by
    ext i
    simp only [Finsupp.coe_tsub, Pi.sub_apply, stripExponent_apply]
    have hi := i.isLt
    have hs := (σ i).isLt
    simp only [weightStaircase,youngShifted,jacobiTrudiContent]
    omega
  simp only [hcond,hdiff]
  by_cases h : ∀ i, 0 ≤ jacobiTrudiContent ρ σ i
  · rw [ite_eq_left h,ite_eq_left h]
    have he (z : ℤ) : (Int.castRingHom (MvPolynomial (Fin r) ℤ)) z = C z := by simp
    rw [he,mul_comm _ (C _),coeff_C_mul,Int.cast_mul]
  · simp [h]

theorem eq_weight {ρ : Fin s → ℕ} (hm : ∑ i, ρ i = m)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Representation ℂ (Equiv.Perm (Fin m)) V)
    (hT : jacobiTrudiYoungCharacter (Fin m) ρ = T.character) :
    rectangularCauchyCoefficient (innerWeight r v) (youngShifted ρ) =
      representationWeight (inner m v) (T.comp (outer m v)) r := by
  ext e
  let k := fun i => e i
  have he : stripExponent k = e := by ext i; simp [k]
  rw [← he]
  apply Int.cast_injective (α:=ℂ)
  rw [cast_coeff ρ hm k,hT,coeff_representationWeight,Int.cast_natCast,← characterPairing_eq_finrank']
  rfl

/-- The Schur function of the degree-v monomial alphabet is the weight
polynomial of an outer Young representation pulled back to the block group. -/
theorem schur_positive {ρ : Fin s → ℕ} (hρ : Antitone ρ) :
    SchurPositive (rectangularCauchyCoefficient (innerWeight r v) (youngShifted ρ)) := by
  obtain ⟨T,hT⟩ := jacobiTrudiYoungCharacter_is_irreducible (Fin (∑ i,ρ i)) s ρ hρ
    (Fintype.card_fin _).symm
  rw [eq_weight rfl T.rep hT]
  exact representationWeight_schurPositive _ _

theorem symmetric (l : Fin s → ℕ) :
    (rectangularCauchyCoefficient (innerWeight r v) l).IsSymmetric := by
  intro σ
  unfold rectangularCauchyCoefficient
  rw [AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change rename σ (if weightStaircase s i ≤ l j then plethysmWeight r v (l j-weightStaircase s i) else 0) =
    if weightStaircase s i ≤ l j then plethysmWeight r v (l j-weightStaircase s i) else 0
  split
  · exact plethysmWeight_isSymmetric _ _ _ σ
  · exact map_zero _

theorem monomial_alphabet :
    (fun a : InnerWeights r v => ∏ i, (X i : MvPolynomial (Fin r) ℤ)^(a.val i)) = innerWeight r v := by
  funext a
  rw [prod_X_pow]
  have h : Finsupp.indicator univ (fun i _ => a.val i) = stripExponent a.val := by
    ext i; simp
  rw [h]
  rfl

end
end Foulkes.FixedScale.Plethysm
