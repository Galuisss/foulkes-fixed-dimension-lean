import Foulkes.Parts.WordTranslationExact
import Foulkes.Parts.WordLieHighest
import Foulkes.Parts.WordWeight

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

def wordTranslationContent (I : Type) [Fintype I] (μ : Fin t → ℕ) : Fin (t + 1) → ℕ :=
  Fin.cons (Fintype.card I - ∑ j, μ j) μ

def exteriorZeroInclude (v : WordEuclidean I (t + 1)) : WordTranslationVectors I t :=
  PiLp.single (β := fun _ : Finset (Fin t) => WordEuclidean I (t + 1)) 2 ∅ v

theorem exteriorZeroInclude_empty (v : WordEuclidean I (t + 1)) :
    exteriorZeroInclude (t := t) v ∅ = v := PiLp.single_eq_same _ _ _

theorem exteriorZeroInclude_nonempty (v : WordEuclidean I (t + 1)) {s : Finset (Fin t)}
    (h : s ≠ ∅) : exteriorZeroInclude v s = 0 := PiLp.single_eq_of_ne _ h _

private theorem exteriorContract_zeroInclude (i : Fin t) (v : WordEuclidean I (t + 1)) :
    exteriorContract i (exteriorZeroInclude v) = 0 := by
  apply PiLp.ext
  intro s
  rw [exteriorContract_apply]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    rfl
  · rw [ite_eq_right hi, exteriorZeroInclude_nonempty _ (insert_nonempty _ _).ne_empty, smul_zero]
    rfl

theorem exteriorCoeffAction_zeroInclude (M : Module.End ℂ (WordEuclidean I (t + 1)))
    (v : WordEuclidean I (t + 1)) :
    exteriorCoeffAction (t := t) M (exteriorZeroInclude v) = exteriorZeroInclude (M v) := by
  apply PiLp.ext
  intro s
  rw [exteriorCoeffAction_apply]
  by_cases hs : s = ∅
  · subst s
    simp only [exteriorZeroInclude_empty]
  · simp only [exteriorZeroInclude_nonempty _ hs, map_zero]

theorem totalTailOperator_empty (E : Fin t → Fin t → Module.End ℂ (WordEuclidean I (t + 1)))
    (i j : Fin t) (z : WordTranslationVectors I t) :
    totalTailOperator E i j z ∅ = E i j (z ∅) := by
  simp only [totalTailOperator, LinearMap.add_apply, PiLp.add_apply, Module.End.mul_apply,
    exteriorCoeffAction_apply, exteriorCreate_apply, notMem_empty, ite_false, add_zero]

theorem totalTailOperator_zeroInclude (E : Fin t → Fin t → Module.End ℂ (WordEuclidean I (t + 1)))
    (i j : Fin t) (v : WordEuclidean I (t + 1)) :
    totalTailOperator E i j (exteriorZeroInclude v) = exteriorZeroInclude (E i j v) := by
  rw [totalTailOperator, LinearMap.add_apply, Module.End.mul_apply, exteriorContract_zeroInclude,
    map_zero, add_zero, exteriorCoeffAction_zeroInclude]

theorem wordTranslationD_singleton (z : WordTranslationVectors I t) (i : Fin t) :
    wordTranslationD z {i} = wordLie 0 i.succ (z ∅) := by
  simp only [wordTranslationD, translationDifferential, LinearMap.sum_apply, Module.End.mul_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  rw [sum_eq_single i]
  · rw [exteriorCreate_apply, ite_eq_left (mem_singleton_self i), erase_singleton, exteriorCoeffAction_apply]
    simp [exteriorInsertionSign, wordTranslationRaise]
  · intro x _ hx
    simp [exteriorCreate_apply, hx]
  · simp

private theorem wordContentInclude_apply_same (l : Fin (t + 1) → ℕ)
    (v : ContentColourings I (Fin (t + 1)) l →₀ ℂ) (w : ContentColourings I (Fin (t + 1)) l) :
    wordContentInclude l v w.val = v w := by
  change (if h : colouringContent w.val = l then v ⟨w.val,congrFun h⟩ else 0) = v w
  rw [dite_eq_left (funext w.property)]
  rfl

private theorem wordContentInclude_upper (l : Fin (t + 1) → ℕ)
    (v : ContentColourings I (Fin (t + 1)) l →₀ ℂ) (hv : v ∈ (space I l).toSubmodule)
    (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) (hA : A.IsUpperTriangular) (hd : ∀ i, A i i = 1) :
    wordEuclideanAction A (wordContentInclude l v) = wordContentInclude l v := by
  apply PiLp.ext
  intro u
  rw [wordEuclideanAction_apply]
  let f (w : PositionColourings I (Fin (t + 1))) :=
    wordContentInclude l v w * colourChangeKernel A u w
  change (∑ w, f w) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => colouringContent w = l) f]
  have h0 : (∑ w : {w : PositionColourings I (Fin (t + 1)) // colouringContent w ≠ l}, f w.val) = 0 := by
    apply sum_eq_zero
    intro w _
    change (if h : colouringContent w.val = l then v ⟨w.val,congrFun h⟩ else 0) * _ = _
    rw [dite_eq_right w.property, zero_mul]
  rw [h0, add_zero]
  let e : {w : PositionColourings I (Fin (t + 1)) // colouringContent w = l} ≃
      ContentColourings I (Fin (t + 1)) l :=
    ⟨fun w => ⟨w.val,congrFun w.property⟩, fun w => ⟨w.val,funext w.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have he := Fintype.sum_equiv e (fun w => f w.val) (fun w => v w * colourChangeKernel A u w.val)
    (fun w => by
      change wordContentInclude l v (e w).val * _ = _
      rw [wordContentInclude_apply_same]
      rfl)
  rw [he]
  exact upperUnitriangular_fixes_highest A hA hd v hv u

private theorem wordShear_upper {i j : Fin t} (h : i < j) (c : ℂ) :
    (wordShear i j c).IsUpperTriangular ∧ ∀ p, wordShear i j c p p = 1 := by
  rw [wordShear_eq_one_add_single]
  constructor
  · intro p q hpq
    change q < p at hpq
    have hn : ¬ (i = p ∧ j = q) := by rintro ⟨rfl,rfl⟩; exact h.not_gt hpq
    simp [Matrix.add_apply, hpq.ne.symm, Matrix.single, hn]
  · intro p
    have hn : ¬ (i = p ∧ j = p) := fun he => h.ne (he.1.trans he.2.symm)
    simp [Matrix.add_apply, Matrix.single, hn]

private theorem wordContentInclude_lie_zero (l : Fin (t + 1) → ℕ)
    (v : ContentColourings I (Fin (t + 1)) l →₀ ℂ) (hv : v ∈ (space I l).toSubmodule)
    {i j : Fin (t + 1)} (h : i < j) :
    wordLie i j (wordContentInclude l v) = 0 :=
  wordLie_zero_of_wordShear_fixes h.ne _ (fun c =>
    wordContentInclude_upper l v hv _ (wordShear_upper h c).1 (wordShear_upper h c).2)

private theorem wordContentInclude_permutation (l : Fin (t + 1) → ℕ)
    (v : ContentColourings I (Fin (t + 1)) l →₀ ℂ) (g : Equiv.Perm I)
    (hv : Y I l g v = v) : wordEuclideanPerm g (wordContentInclude l v) = wordContentInclude l v := by
  apply PiLp.ext
  intro u
  rw [wordEuclideanPerm_apply]
  by_cases h : colouringContent u = l
  · let w : ContentColourings I (Fin (t + 1)) l := ⟨u,congrFun h⟩
    change wordContentInclude l v (g⁻¹ • w).val = wordContentInclude l v w.val
    rw [wordContentInclude_apply_same,wordContentInclude_apply_same]
    have he := congrArg (fun f : ContentColourings I (Fin (t + 1)) l →₀ ℂ =>
      f (g • (g⁻¹ • w))) hv
    change Finsupp.mapDomain (g • ·) v (g • (g⁻¹ • w)) = _ at he
    rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g), smul_inv_smul] at he
    exact he
  · have hh : colouringContent (g⁻¹ • u) ≠ l := by
      rw [funext (colouringContent_smul (g⁻¹) u)]
      exact h
    change (if he : colouringContent (g⁻¹ • u) = l then v ⟨g⁻¹ • u,congrFun he⟩ else 0) =
      if he : colouringContent u = l then v ⟨u,congrFun he⟩ else 0
    rw [dite_eq_right hh, dite_eq_right h]

private theorem wordContentInclude_diagonal_lie (l : Fin (t + 1) → ℕ)
    (v : ContentColourings I (Fin (t + 1)) l →₀ ℂ) (i : Fin (t + 1)) :
    wordLie i i (wordContentInclude l v) = (l i : ℂ) • wordContentInclude l v := by
  apply PiLp.ext
  intro u
  rw [wordLie_diagonal_apply]
  change (colouringContent u i : ℂ) * wordContentInclude l v u = (l i : ℂ) * wordContentInclude l v u
  by_cases hu : colouringContent u = l
  · rw [hu]
  · have hz : wordContentInclude l v u = 0 := dite_eq_right hu
    rw [hz,mul_zero,mul_zero]

variable (G : Subgroup (Equiv.Perm I)) (μ : Fin t → ℕ)

private theorem wordTranslationZero_diagonal {z : WordTranslationVectors I t}
    (hz : z ∈ wordTranslationSpace G μ 0) (a : Fin (t + 1) → ℂ) :
    wordEuclideanAction (Matrix.diagonal a) (z ∅) = columnCharacter (wordTranslationContent I μ) a • z ∅ := by
  apply PiLp.ext
  intro w
  rw [wordEuclideanAction_diagonal]
  change columnCharacter (colouringContent w) a * z ∅ w =
    columnCharacter (wordTranslationContent I μ) a * z ∅ w
  by_cases hw : z ∅ w = 0
  · rw [hw,mul_zero,mul_zero]
  · have he : colouringContent w = wordTranslationContent I μ := by
      funext i
      cases i using Fin.cases with
      | zero => simpa [wordTranslationContent] using wordTranslation_head_content hz ∅ w hw
      | succ j => simpa [wordTranslationContent] using wordTranslation_tail_content hz ∅ w hw j
    rw [he]

private theorem wordTranslationZero_upper {z : WordTranslationVectors I t}
    (hz : z ∈ wordTranslationSpace G μ 0) (hD : wordTranslationD z = 0)
    (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) (hA : A.IsUpperTriangular) (hd : ∀ i, A i i = 1) :
    wordEuclideanAction A (z ∅) = z ∅ := by
  apply wordEuclideanAction_upper_of_wordLie_zero _ _ A hA hd
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j =>
      rw [← wordTranslationD_singleton z j, hD]
      rfl
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    | succ j =>
      have h := congrArg (fun y : WordTranslationVectors I t => y ∅)
        (hz.2.2.1 j i (Fin.succ_lt_succ_iff.1 hij))
      rwa [totalTailOperator_empty] at h

private theorem wordTranslationZero_fixed {z : WordTranslationVectors I t}
    (hz : z ∈ wordTranslationSpace G μ 0) (g : G) :
    wordEuclideanPerm g.val (z ∅) = z ∅ := by
  have h := congrArg (fun y : WordTranslationVectors I t => y ∅) (hz.2.2.2 g)
  exact h

private def wordTranslationZeroRead :
    ↥(wordTranslationMap G μ 0).ker →ₗ[ℂ] ↥(subgroupHighest G (wordTranslationContent I μ)) where
  toFun z := by
    have hGrade := z.val.property
    have hClosed : wordTranslationD z.val.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.1 z.property)
    refine ⟨⟨wordContentVector _ (z.val.val ∅),wordContentVector_mem_highest _ _ ?_ ?_⟩,?_⟩
    · exact wordTranslationZero_diagonal G μ hGrade
    · exact wordTranslationZero_upper G μ hGrade hClosed
    · intro g
      exact Subtype.ext (wordContentVector_fixed G _ _ (wordTranslationZero_fixed G μ hGrade) g)
  map_add' u v := by apply Subtype.ext; apply Subtype.ext; ext w : 1; rfl
  map_smul' c u := by apply Subtype.ext; apply Subtype.ext; ext w : 1; rfl

private theorem wordTranslationZeroRead_injective : Function.Injective (wordTranslationZeroRead G μ) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  apply PiLp.ext
  intro s
  by_cases hs : s = ∅
  · subst s
    have he := congrArg (fun w : ↥(subgroupHighest G (wordTranslationContent I μ)) =>
      wordContentInclude (wordTranslationContent I μ) w.val.val) h
    change wordContentInclude _ (wordContentVector _ (u.val.val ∅)) =
      wordContentInclude _ (wordContentVector _ (v.val.val ∅)) at he
    rwa [wordContentInclude_wordContentVector _ _ (wordTranslationZero_diagonal G μ u.val.property),
      wordContentInclude_wordContentVector _ _ (wordTranslationZero_diagonal G μ v.val.property)] at he
  · have he : s.card ≠ 0 := fun h => hs (card_eq_zero.1 h)
    rw [u.val.property.1 s he,v.val.property.1 s he]

theorem exteriorZeroInclude_smul (a : ℂ) (v : WordEuclidean I (t + 1)) :
    exteriorZeroInclude (t := t) (a • v) = a • exteriorZeroInclude v := by
  apply PiLp.ext
  intro s
  by_cases hs : s = ∅
  · subst s
    simp only [PiLp.smul_apply, exteriorZeroInclude_empty]
  · simp only [PiLp.smul_apply, exteriorZeroInclude_nonempty _ hs, smul_zero]

private theorem exteriorZeroInclude_add (v w : WordEuclidean I (t + 1)) :
    exteriorZeroInclude (t := t) (v + w) = exteriorZeroInclude v + exteriorZeroInclude w := by
  apply PiLp.ext
  intro s
  by_cases hs : s = ∅
  · subst s
    simp only [PiLp.add_apply, exteriorZeroInclude_empty]
  · simp only [PiLp.add_apply, exteriorZeroInclude_nonempty _ hs, add_zero]

private theorem exteriorZeroInclude_zero :
    exteriorZeroInclude (I := I) (t := t) 0 = 0 := by
  apply PiLp.ext
  intro s
  by_cases hs : s = ∅
  · subst s
    rw [exteriorZeroInclude_empty]
    rfl
  · rw [exteriorZeroInclude_nonempty _ hs]
    rfl

private theorem wordTranslationZeroInclude_mem (w : ↥(subgroupHighest G (wordTranslationContent I μ))) :
    exteriorZeroInclude (wordContentInclude _ w.val.val) ∈ wordTranslationSpace G μ 0 := by
  let x := wordContentInclude (wordTranslationContent I μ) w.val.val
  refine ⟨fun s hs => exteriorZeroInclude_nonempty x (fun h => hs (h ▸ card_empty)), ?_, ?_, ?_⟩
  · intro i
    rw [totalTailOperator_zeroInclude]
    change exteriorZeroInclude (wordLie i.succ i.succ x) = _
    rw [wordContentInclude_diagonal_lie, exteriorZeroInclude_smul]
    rfl
  · intro i j h
    rw [totalTailOperator_zeroInclude]
    change exteriorZeroInclude (wordLie j.succ i.succ x) = _
    rw [wordContentInclude_lie_zero _ _ w.val.property (Fin.succ_lt_succ_iff.2 h), exteriorZeroInclude_zero]
  · intro g
    rw [exteriorCoeffAction_zeroInclude, wordContentInclude_permutation]
    exact congrArg Subtype.val (w.property g)

private theorem wordTranslationZeroInclude_closed (w : ↥(subgroupHighest G (wordTranslationContent I μ))) :
    wordTranslationD (exteriorZeroInclude (wordContentInclude _ w.val.val)) = 0 := by
  have hz := wordTranslationD_mem (wordTranslationZeroInclude_mem G μ w)
  apply PiLp.ext
  intro s
  by_cases hs : s.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.1 hs
    rw [wordTranslationD_singleton, exteriorZeroInclude_empty,
      wordContentInclude_lie_zero _ _ w.val.property (Fin.succ_pos i)]
    rfl
  · exact hz.1 s hs

private def wordTranslationZeroInclude :
    ↥(subgroupHighest G (wordTranslationContent I μ)) →ₗ[ℂ] ↥(wordTranslationMap G μ 0).ker where
  toFun w := ⟨⟨exteriorZeroInclude (wordContentInclude _ w.val.val),wordTranslationZeroInclude_mem G μ w⟩,
    LinearMap.mem_ker.2 (Subtype.ext (wordTranslationZeroInclude_closed G μ w))⟩
  map_add' u v := by
    apply Subtype.ext
    apply Subtype.ext
    change exteriorZeroInclude ((wordContentInclude _) (u.val.val + v.val.val)) = _
    rw [map_add, exteriorZeroInclude_add]
    rfl
  map_smul' c u := by
    apply Subtype.ext
    apply Subtype.ext
    change exteriorZeroInclude ((wordContentInclude _) (c • u.val.val)) = _
    rw [map_smul, exteriorZeroInclude_smul]
    rfl

private theorem wordTranslationZeroInclude_injective : Function.Injective (wordTranslationZeroInclude G μ) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  ext w : 1
  have he := congrArg (fun z : ↥(wordTranslationMap G μ 0).ker => z.val.val ∅ w.val) h
  change exteriorZeroInclude (wordContentInclude _ u.val.val) ∅ w.val =
    exteriorZeroInclude (wordContentInclude _ v.val.val) ∅ w.val at he
  simpa only [exteriorZeroInclude_empty, wordContentInclude_apply_same] using he

/-- The translation differential in degree zero has the actual highest-weight kernel. -/
theorem wordTranslationZero_finrank :
    Module.finrank ℂ (wordTranslationMap G μ 0).ker =
      Module.finrank ℂ (subgroupHighest G (wordTranslationContent I μ)) := by
  exact le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (wordTranslationZeroRead_injective G μ))
    (LinearMap.finrank_le_finrank_of_injective (wordTranslationZeroInclude_injective G μ))

end
end Foulkes.FixedScale.Parts
