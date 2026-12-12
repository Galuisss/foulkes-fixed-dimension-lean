import Foulkes.Parts.WordLie
import Foulkes.Parts.TranslationCovariance

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

abbrev WordTranslationVectors (I : Type) [Fintype I] (t : ℕ) :=
  ExteriorVectors t (WordEuclidean I (t + 1))

def wordTranslationRaise (i : Fin t) : Module.End ℂ (WordEuclidean I (t + 1)) :=
  wordLie 0 i.succ

def wordTranslationLower (i : Fin t) : Module.End ℂ (WordEuclidean I (t + 1)) :=
  wordLie i.succ 0

def wordTailAction (i j : Fin t) : Module.End ℂ (WordEuclidean I (t + 1)) :=
  wordLie i.succ j.succ

def wordTranslationD : Module.End ℂ (WordTranslationVectors I t) :=
  translationDifferential wordTranslationRaise

def wordTranslationDAdj : Module.End ℂ (WordTranslationVectors I t) :=
  translationCodifferential wordTranslationLower

theorem wordTranslationD_adjoint : (wordTranslationD (I := I) (t := t)).adjoint = wordTranslationDAdj :=
  translationDifferential_adjoint _ _ (fun _ => wordLie_adjoint _ _)

theorem wordTranslationD_sq_zero : (wordTranslationD (I := I) (t := t)) * wordTranslationD = 0 := by
  apply translationDifferential_sq_zero
  intro i j
  apply sub_eq_zero.mp
  rw [wordTranslationRaise, wordTranslationRaise, wordLie_commutator]
  simp

theorem wordTailAction_commute_D (i j : Fin t) :
    Commute (totalTailOperator (wordTailAction (I := I)) i j) wordTranslationD := by
  apply totalTailOperator_commute_differential
  intro i j k
  rw [wordTailAction, wordTranslationRaise, wordLie_commutator]
  by_cases h : i = k <;> simp [wordTranslationRaise, Fin.succ_inj, h, eq_comm]

theorem wordTailAction_commute_DAdj (i j : Fin t) :
    Commute (totalTailOperator (wordTailAction (I := I)) i j) wordTranslationDAdj := by
  apply totalTailOperator_commute_codifferential (R := wordTranslationRaise)
  · intro i j k
    rw [wordTailAction, wordTranslationRaise, wordLie_commutator]
    by_cases h : i = k <;> simp [wordTranslationRaise, Fin.succ_inj, h, eq_comm]
  · exact fun _ => wordLie_adjoint _ _
  · exact fun _ _ => wordLie_adjoint _ _

theorem wordTranslationD_perm (g : Equiv.Perm I) :
    Commute (exteriorCoeffAction (t := t) (wordEuclideanPerm g)) wordTranslationD := by
  apply LinearMap.ext
  intro z
  change exteriorCoeffAction (wordEuclideanPerm g) (wordTranslationD z) =
    wordTranslationD (exteriorCoeffAction (wordEuclideanPerm g) z)
  simp only [wordTranslationD, translationDifferential, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  apply sum_congr rfl
  intro i _
  rw [← exteriorCreate_coeff_commute]
  congr 1
  apply PiLp.ext
  intro s
  exact (wordLie_perm g 0 i.succ (z s)).symm

theorem wordTranslationDAdj_perm (g : Equiv.Perm I) :
    Commute (exteriorCoeffAction (t := t) (wordEuclideanPerm g)) wordTranslationDAdj := by
  apply LinearMap.ext
  intro z
  change exteriorCoeffAction (wordEuclideanPerm g) (wordTranslationDAdj z) =
    wordTranslationDAdj (exteriorCoeffAction (wordEuclideanPerm g) z)
  simp only [wordTranslationDAdj, translationCodifferential, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  apply sum_congr rfl
  intro i _
  rw [← exteriorContract_coeff_commute]
  congr 1
  apply PiLp.ext
  intro s
  exact (wordLie_perm g i.succ 0 (z s)).symm

private theorem commute_apply {F K : Module.End ℂ (WordTranslationVectors I t)} (h : Commute F K)
    (z : WordTranslationVectors I t) : F (K z) = K (F z) :=
  congrArg (fun M : Module.End ℂ (WordTranslationVectors I t) => M z) h.eq

/-- Highest vectors of total tail content μ in the degree-q translation cochains.
The position group acts on the word coefficients. -/
def wordTranslationSpace (G : Subgroup (Equiv.Perm I)) (μ : Fin t → ℕ) (q : ℕ) :
    Submodule ℂ (WordTranslationVectors I t) where
  carrier := {z |
    (∀ s : Finset (Fin t), s.card ≠ q → z s = 0) ∧
    (∀ i, totalTailOperator wordTailAction i i z = (μ i : ℂ) • z) ∧
    (∀ i j, j < i → totalTailOperator wordTailAction j i z = 0) ∧
    ∀ g : G, exteriorCoeffAction (wordEuclideanPerm g.val) z = z}
  zero_mem' := by
    simp
  add_mem' := by
    intro x y hx hy
    rcases hx with ⟨hGx,hDx,hUx,hPx⟩
    rcases hy with ⟨hGy,hDy,hUy,hPy⟩
    exact ⟨fun s hs => by change x s + y s = 0; rw [hGx s hs,hGy s hs,add_zero],
      fun i => by rw [map_add,hDx,hDy,smul_add],
      fun i j hj => by rw [map_add,hUx i j hj,hUy i j hj,add_zero],
      fun g => by rw [map_add,hPx,hPy]⟩
  smul_mem' := by
    intro a x hx
    rcases hx with ⟨hGx,hDx,hUx,hPx⟩
    exact ⟨fun s hs => by change a • x s = 0; rw [hGx s hs,smul_zero],
      fun i => by rw [map_smul,hDx,smul_comm],
      fun i j hj => by rw [map_smul,hUx i j hj,smul_zero],
      fun g => by rw [map_smul,hPx]⟩

theorem wordTranslationD_mem {G : Subgroup (Equiv.Perm I)} {μ : Fin t → ℕ} {q : ℕ}
    {z : WordTranslationVectors I t} (hz : z ∈ wordTranslationSpace G μ q) :
    wordTranslationD z ∈ wordTranslationSpace G μ (q + 1) := by
  rcases hz with ⟨hG,hD,hU,hP⟩
  refine ⟨fun s hs => ?_, fun i => ?_, fun i j h => ?_, fun g => ?_⟩
  · simp only [wordTranslationD, translationDifferential, LinearMap.sum_apply, Module.End.mul_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    rw [exteriorCreate_apply]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, exteriorCoeffAction_apply, hG, map_zero, smul_zero]
      intro h
      exact hs ((card_erase_add_one hi).symm.trans (congrArg (· + 1) h))
    · rw [ite_eq_right hi]
  · rw [commute_apply (wordTailAction_commute_D (I := I) i i), hD, map_smul]
  · rw [commute_apply (wordTailAction_commute_D (I := I) j i), hU i j h, map_zero]
  · rw [commute_apply (wordTranslationD_perm (t := t) g.val), hP g]

theorem wordTranslationDAdj_mem {G : Subgroup (Equiv.Perm I)} {μ : Fin t → ℕ} {q : ℕ}
    {z : WordTranslationVectors I t} (hz : z ∈ wordTranslationSpace G μ (q + 1)) :
    wordTranslationDAdj z ∈ wordTranslationSpace G μ q := by
  rcases hz with ⟨hG,hD,hU,hP⟩
  refine ⟨fun s hs => ?_, fun i => ?_, fun i j h => ?_, fun g => ?_⟩
  · simp only [wordTranslationDAdj, translationCodifferential, LinearMap.sum_apply, Module.End.mul_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    rw [exteriorContract_apply]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, exteriorCoeffAction_apply, hG, map_zero, smul_zero]
      intro h
      exact hs (Nat.add_right_cancel ((card_insert_of_notMem hi).symm.trans h))
  · rw [commute_apply (wordTailAction_commute_DAdj (I := I) i i), hD, map_smul]
  · rw [commute_apply (wordTailAction_commute_DAdj (I := I) j i), hU i j h, map_zero]
  · rw [commute_apply (wordTranslationDAdj_perm (t := t) g.val), hP g]

end
end Foulkes.FixedScale.Parts
