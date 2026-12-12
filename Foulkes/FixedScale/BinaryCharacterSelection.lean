import Foulkes.Parts.RepresentationWeights
import Foulkes.Finite.CharacterVirtual

open scoped BigOperators Classical
open MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter Representation

namespace Foulkes.FixedScale

open Parts

private theorem binaryWeight_eq_sum_of_characters {P G H V J : Type} [Fintype P]
    [Group G] [Fintype G] [Group H] [Fintype H] [Fintype J]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (γ : G →* Equiv.Perm P) (π : G →* H) (U : Representation ℂ H V)
    (T : J → ComplexIrrep H) (hT : ∀ g, U.character g = ∑ j, (T j).rep.character g) (r : ℕ) :
    representationWeight γ (U.comp π) r = ∑ j, representationWeight γ ((T j).rep.comp π) r := by
  ext e
  let k : Fin r → ℕ := fun i ↦ e i
  have he : stripExponent k = e := by ext i; simp [k]
  rw [← he,coeff_sum,coeff_representationWeight]
  simp_rw [coeff_representationWeight]
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sum]
  simp only [Int.cast_natCast,← characterPairing_eq_finrank']
  have hχ (g : G) : Representation.character (U.comp π) g = ∑ j, (1 : ℂ)*Representation.character ((T j).rep.comp π) g := by
    simp only [one_mul]
    exact hT (π g)
  rw [funext hχ,characterPairing_sum_left]
  simp only [one_mul]

/-- Selecting a separated finite family of irreducibles from a genuine
character leaves a Schur-positive remainder after pullback to any finite
position action. -/
theorem binaryWeight_sub_selected_schurPositive {P G H V J : Type} [Fintype P]
    [Group G] [Fintype G] [Group H] [Fintype H] [Fintype J]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (γ : G →* Equiv.Perm P) (π : G →* H) (U : Representation ℂ H V)
    (S : J → ComplexIrrep H) (mult : J → ℕ)
    (hsep : ∀ i j, Nonempty (Representation.Equiv (S i).rep (S j).rep) → i = j)
    (hmult : ∀ j, characterPairing (S j).rep.character U.character = (mult j : ℂ)) (r : ℕ) :
    SchurPositive (representationWeight γ (U.comp π) r-
      ∑ j, C (mult j : ℤ)*representationWeight γ ((S j).rep.comp π) r) := by
  classical
  obtain ⟨n,T,hT⟩ := character_eq_sum_irreducibles U
  let good (j : J) (i : Fin n) : Prop := Nonempty (Representation.Equiv (S j).rep (T i).rep)
  have hEq (j : J) (i : Fin n) (hg : good j i) : (S j).rep.character = (T i).rep.character := by
    obtain ⟨e⟩ := hg
    exact Representation.char_iso e
  have hUnique (j k : J) (i : Fin n) (hj : good j i) (hk : good k i) : j = k := by
    obtain ⟨e⟩ := hj
    obtain ⟨f⟩ := hk
    exact hsep j k ⟨e.trans f.symm⟩
  have hMult (j : J) : (mult j : ℤ) = ∑ i : Fin n, if good j i then 1 else 0 := by
    let : Invertible (Nat.card H : ℂ) :=
      invertibleOfNonzero (by exact_mod_cast (Nat.card_pos (α := H)).ne')
    have hPair (i : Fin n) : characterPairing (S j).rep.character (T i).rep.character =
        if good j i then 1 else 0 := by
      rw [characterPairing,Representation.char_orthonormal]
    have h' := hmult j
    rw [show U.character = fun g ↦ ∑ i, (1 : ℂ)*(T i).rep.character g by
      funext g; simpa only [one_mul] using hT g,characterPairing_sum] at h'
    simp_rw [one_mul,hPair] at h'
    exact_mod_cast h'.symm
  let Δ := stripAlternant (weightStaircase r)
  intro shape hshape
  let e := stripExponent (youngShifted shape)
  let V (i : Fin n) := (representationWeight γ ((T i).rep.comp π) r*Δ).coeff e
  let W (j : J) := (representationWeight γ ((S j).rep.comp π) r*Δ).coeff e
  have hV (i : Fin n) : 0 ≤ V i := representationWeight_schurPositive _ _ _ hshape
  have hW (j : J) (i : Fin n) (hg : good j i) : W j = V i := by
    have hWeight : representationWeight γ ((S j).rep.comp π) r =
        representationWeight γ ((T i).rep.comp π) r := by
      ext e'
      let k : Fin r → ℕ := fun v ↦ e' v
      have he : stripExponent k = e' := by ext v; simp [k]
      rw [← he,coeff_representationWeight,coeff_representationWeight]
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_natCast,Int.cast_natCast,← characterPairing_eq_finrank',← characterPairing_eq_finrank']
      have hχ (g : G) : Representation.character ((S j).rep.comp π) g = Representation.character ((T i).rep.comp π) g :=
        congrFun (hEq j i hg) (π g)
      rw [funext hχ]
    unfold W V
    rw [hWeight]
  rw [binaryWeight_eq_sum_of_characters γ π U T hT,sub_mul,coeff_sub]
  simp only [Finset.sum_mul,coeff_sum,mul_assoc,coeff_C_mul]
  change 0 ≤ (∑ i, V i)-(∑ j, (mult j : ℤ)*W j)
  apply sub_nonneg.mpr
  calc
    _ = ∑ j : J, ∑ i : Fin n, (if good j i then V i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hMult j,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ ↦ by
        by_cases h : good j i
        · rw [ite_eq_left h,ite_eq_left h,one_mul,hW j i h]
        · simp only [ite_eq_right h,zero_mul])
    _ = ∑ i : Fin n, ∑ j : J, (if good j i then V i else 0) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : ∃ j, good j i
      · obtain ⟨j,hj⟩ := h
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
          (fun k _ hk ↦ ite_eq_right (fun hkg ↦ hk (hUnique k j i hkg hj))),ite_eq_left hj]
      · have hnone (j : J) : ¬good j i := fun hj ↦ h ⟨j,hj⟩
        simp only [ite_eq_right (hnone _),Finset.sum_const_zero]
        exact hV i

end Foulkes.FixedScale
