import Foulkes.FixedScale.BinaryCharacterSelection
import Foulkes.FixedScale.BinaryTailPositive
import Foulkes.FixedScale.BinaryTableauDegree

open scoped BigOperators Classical
open MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter Representation

namespace Foulkes.FixedScale

open Parts Plethysm

private theorem allOneColours_injective {n : ℕ}
    (c : ContentColourings (Fin n) (Fin n) (fun _ ↦ 1)) : Function.Injective c.val := by
  intro i j hij
  let S := {k : Fin n // c.val k = c.val i}
  have hS : Fintype.card S = 1 := by
    have h := c.property (c.val i)
    unfold colouringContent at h
    rw [Nat.card_eq_fintype_card] at h
    exact h
  let : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS.le
  exact congrArg Subtype.val (Subsingleton.elim (⟨i,rfl⟩ : S) ⟨j,hij.symm⟩)

private theorem permutation_allOne_character (n : ℕ) (g : Equiv.Perm (Fin n)) :
    (youngPermutationRep (Fin n) (Fin n) (fun _ ↦ 1)).character g =
      if g = 1 then (n.factorial : ℂ) else 0 := by
  by_cases hg : g = 1
  · subst g
    rw [ite_eq_left rfl]
    change (permutationRep _ _).character 1 = _
    rw [permutationRep_character]
    let e : {c : ContentColourings (Fin n) (Fin n) (fun _ ↦ 1) // (1 : Equiv.Perm (Fin n)) • c = c} ≃
        ContentColourings (Fin n) (Fin n) (fun _ ↦ 1) :=
      ⟨Subtype.val,fun c ↦ ⟨c,one_smul _ _⟩,fun c ↦ Subtype.ext rfl,fun _ ↦ rfl⟩
    rw [Nat.card_congr e]
    have h := contentColourings_card_eq_multinomial (Fin n) n (fun _ ↦ 1) (by simp)
    have ht := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) (fun _ ↦ 1)
    simp only [Nat.factorial_one,Finset.prod_const_one,one_mul,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,mul_one] at ht
    exact_mod_cast h.trans ht
  · rw [ite_eq_right hg]
    change (permutationRep _ _).character g = _
    rw [permutationRep_character]
    have he : IsEmpty {c : ContentColourings (Fin n) (Fin n) (fun _ ↦ 1) // g • c = c} := by
      refine ⟨fun c ↦ hg ?_⟩
      have hx (i : Fin n) : c.val.val (g.symm i) = c.val.val i :=
        congrFun (congrArg Subtype.val c.property) i
      have he' : g.symm = 1 := Equiv.ext (fun i ↦ allOneColours_injective c.val (hx i))
      exact inv_eq_one.mp (show (g⁻¹ : Equiv.Perm (Fin n)) = 1 from he')
    simp

private theorem permutation_allOne_pairing (n : ℕ) (χ : Equiv.Perm (Fin n) → ℂ) :
    characterPairing χ (youngPermutationRep (Fin n) (Fin n) (fun _ ↦ 1)).character = χ 1 := by
  unfold characterPairing
  simp_rw [permutation_allOne_character]
  have hsum : (∑ g : Equiv.Perm (Fin n), (if g = 1 then (n.factorial : ℂ) else 0)*χ g⁻¹) =
      χ 1*(n.factorial : ℂ) := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp [mul_comm]
    · intro g _ hg
      simp only [ite_eq_right hg,zero_mul]
    · simp
  rw [hsum,Nat.card_perm,Nat.card_fin]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

private theorem binaryAllOne_weight_eq_completePower (r v n : ℕ) :
    representationWeight (inner n v) ((youngPermutationRep (Fin n) (Fin n) (fun _ ↦ 1)).comp (outer n v)) r =
      (completeWeight (innerWeight r v) 1)^n := by
  ext e
  let k : Fin r → ℕ := fun i ↦ e i
  have he : stripExponent k = e := by ext i; simp [k]
  rw [← he,coeff_representationWeight]
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_natCast,← characterPairing_eq_finrank']
  have hh := Plethysm.pairing_eq_coeff (s := n) n v (fun _ ↦ 1) k
  rw [coeff_cauchyPairPolynomial,ite_eq_left (by simp),Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact hh

noncomputable def binarySingleColorTableauSum (r v K n : ℕ) : MvPolynomial (Fin r) ℤ :=
  ∑ ρ : ↥(binaryPartitionSet K n),
    C (binaryStandardCount ⟨ρ.val,(binaryPartitionSet_mem_iff.mp ρ.property).2⟩ : ℤ)*
      rectangularCauchyCoefficient (innerWeight r v) (binaryShiftedPartition ρ.val)

/-- For one color the selected Jacobi--Trudi terms, weighted by their
standard tableau counts, are Schur-dominated by the color's full
outer regular representation. -/
theorem binarySingleColorTableauSum_schur_le (r v K n : ℕ) :
    SchurPositive ((completeWeight (innerWeight r v) 1)^n-binarySingleColorTableauSum r v K n) := by
  let J := ↥(binaryPartitionSet K n)
  have hj (ρ : J) : (∑ i, ρ.val i) = Fintype.card (Fin n) ∧ Antitone ρ.val := by
    simpa only [Fintype.card_fin] using binaryPartitionSet_mem_iff.mp ρ.property
  have hIr (ρ : J) := jacobiTrudiYoungCharacter_is_irreducible (Fin n) K ρ.val (hj ρ).2 (hj ρ).1
  choose T hT using hIr
  let mult (ρ : J) := binaryStandardCount ⟨ρ.val,(hj ρ).2⟩
  have hSep (ρ τ : J) : Nonempty (Representation.Equiv (T ρ).rep (T τ).rep) → ρ = τ := by
    rintro ⟨e⟩
    have he := Representation.char_iso e
    rw [← hT ρ,← hT τ] at he
    have horth := jacobiTrudiYoungCharacter_orthogonality (Fin n) K ρ.val τ.val (hj ρ).2 (hj τ).2 (hj ρ).1 (hj τ).1
    rw [← he,jacobiTrudiYoungCharacter_norm_one (Fin n) K ρ.val (hj ρ).2 (hj ρ).1] at horth
    split_ifs at horth with h
    · exact Subtype.ext h
    · exact (one_ne_zero horth).elim
  have hMult (ρ : J) : characterPairing (T ρ).rep.character
      (youngPermutationRep (Fin n) (Fin n) (fun _ ↦ 1)).character = (mult ρ : ℂ) := by
    rw [permutation_allOne_pairing]
    have h := binaryJacobiTrudi_degree_eq_standardCount (Fin n) ρ.val (hj ρ).2 (hj ρ).1
    rw [hT ρ,Representation.char_one,Complex.natCast_re] at h
    rw [Representation.char_one]
    exact_mod_cast h
  have h := binaryWeight_sub_selected_schurPositive (inner n v) (outer n v)
    (youngPermutationRep (Fin n) (Fin n) (fun _ ↦ 1)) T mult hSep hMult r
  rw [binaryAllOne_weight_eq_completePower] at h
  have hP (ρ : J) : representationWeight (inner n v) ((T ρ).rep.comp (outer n v)) r =
      rectangularCauchyCoefficient (innerWeight r v) (binaryShiftedPartition ρ.val) := by
    exact (Plethysm.eq_weight (by simpa only [Fintype.card_fin] using (hj ρ).1) (T ρ).rep (hT ρ)).symm
  simpa only [binarySingleColorTableauSum,hP,mult] using h

end Foulkes.FixedScale
