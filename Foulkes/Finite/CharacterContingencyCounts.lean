import Foulkes.Finite.CharacterContingency
import Foulkes.Finite.YoungOrthogonality

namespace OAI.Problem346.FiniteCharacter
noncomputable section
open scoped BigOperators Classical
open Representation

abbrev ContingencyEntries (n N : ℕ) (rows cols : Fin n → ℕ) :=
  ↥((Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) N).filter
    (fun a => Foulkes.Finite.youngRowSum a = rows ∧ Foulkes.Finite.youngColSum a = cols))

/-- Curried matrices and the executable's finite pi-antidiagonal entries are
exactly the same contingency objects. -/
def contingencyEntriesEquiv (n N : ℕ) (rows cols : Fin n → ℕ)
    (hdegree : ∑ i, rows i = N) :
    Contingency rows cols ≃ ContingencyEntries n N rows cols where
  toFun M := by
    let a : Fin n × Fin n → ℕ := fun p => M.val p.1 p.2
    have hr : Foulkes.Finite.youngRowSum a = rows := funext M.property.1
    have hc : Foulkes.Finite.youngColSum a = cols := funext M.property.2
    have ht : (∑ p, a p) = N := by
      rw [Fintype.sum_prod_type]
      simp only [a]
      simp_rw [M.property.1]
      exact hdegree
    exact ⟨a, by simp [Finset.mem_filter, Finset.mem_piAntidiag, ht, hr, hc]⟩
  invFun a := ⟨fun i j => a.val (i, j),
    fun i => congrFun (Finset.mem_filter.mp a.property).2.1 i,
    fun j => congrFun (Finset.mem_filter.mp a.property).2.2 j⟩
  left_inv M := rfl
  right_inv a := rfl

/-- The explicit finite enumeration is the cardinality of ordinary-margin tables. -/
theorem youngContingencyCount_eq_card (n N : ℕ) (rows cols : Fin n → ℕ)
    (hdegree : ∑ i, rows i = N) :
    Foulkes.Finite.youngContingencyCount n N rows cols = (Nat.card (Contingency rows cols) : ℤ) := by
  rw [Nat.card_congr (contingencyEntriesEquiv n N rows cols hdegree)]
  unfold Foulkes.Finite.youngContingencyCount
  simp only [ContingencyEntries, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Actual trace-character pairing equals the executable's explicit contingency
count, so finite signed Cauchy identities apply to the genuine Young modules. -/
theorem young_characterPairing_eq_executable_contingency {I : Type} [Fintype I]
    (n N : ℕ) (rows cols : Fin n → ℕ) (hdegree : ∑ i, rows i = N)
    (hpositions : Fintype.card I = N) :
    characterPairing (youngPermutationRep I (Fin n) rows).character
      (youngPermutationRep I (Fin n) cols).character =
      (Foulkes.Finite.youngContingencyCount n N rows cols : ℂ) := by
  rw [young_characterPairing_eq_contingency rows cols (hdegree.trans hpositions.symm),
    youngContingencyCount_eq_card n N rows cols hdegree]
  simp

end
end OAI.Problem346.FiniteCharacter
