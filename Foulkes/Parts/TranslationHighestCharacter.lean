import Foulkes.Parts.TranslationRowsCharacter
import Foulkes.Parts.TranslationRowsDimension
import Foulkes.Parts.WordNaturalWeight
import Foulkes.Parts.WordTailHighest
import Foulkes.Parts.WordTailAction

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}

private theorem wordTailPositions_card (w : TranslationGridWord v a t) :
    (wordTailPositions w).card = ∑ i : Fin t, colouringContent w i.succ := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin v × Fin a))) (p := fun p => w p = 0)
  have h' := content_sum w
  rw [Fin.sum_univ_succ] at h'
  rw [card_univ,← h'] at h
  have h0 : (univ.filter (fun p : Fin v × Fin a => w p = 0)).card = colouringContent w 0 := by
    rw [colouringContent,Nat.card_eq_fintype_card,Fintype.card_subtype]
  change (univ.filter (fun p : Fin v × Fin a => w p = 0)).card + (wordTailPositions w).card = _ at h
  omega

private theorem wordDiag_content {I : Type} [Fintype I] {z : WordEuclidean I t}
    {μ : Fin t → ℕ} (hD : ∀ i, wordLie i i z = (μ i : ℂ) • z) {w : PositionColourings I (Fin t)}
    (hw : z w ≠ 0) :
    colouringContent w = μ := by
  funext i
  have h := congrArg (fun y : WordEuclidean I t => y w) (hD i)
  change wordLie i i z w = (μ i : ℂ) * z w at h
  rw [wordLie_diagonal_apply] at h
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hw h)

private theorem gridTailDiag_support {z : GridWords v a t} (μ : Fin t → ℕ)
    (hD : ∀ i : Fin t, wordLie i.succ i.succ z = (μ i : ℂ) • z)
    {n : ℕ} (hn : ∑ i, μ i = n) (w : TranslationGridWord v a t)
    (hw : (wordTailPositions w).card ≠ n) : z w = 0 := by
  by_contra hz
  apply hw
  rw [wordTailPositions_card,← hn]
  apply sum_congr rfl
  intro i _
  have h := congrArg (fun y : GridWords v a t => y w) (hD i)
  change wordLie i.succ i.succ z w = (μ i : ℂ) * z w at h
  rw [wordLie_diagonal_apply] at h
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hz h)

private theorem wordDiag_action {I : Type} [Fintype I] {z : WordEuclidean I t} {μ : Fin t → ℕ}
    (hD : ∀ i, wordLie i i z = (μ i : ℂ) • z) (x : Fin t → ℂ) :
    wordEuclideanAction (Matrix.diagonal x) z = columnCharacter μ x • z := by
  apply PiLp.ext
  intro w
  rw [wordEuclideanAction_diagonal]
  change columnCharacter (colouringContent w) x * z w = columnCharacter μ x * z w
  by_cases hw : z w = 0
  · rw [hw,mul_zero,mul_zero]
  · rw [wordDiag_content hD hw]

private theorem wordContentInclude_diag {I : Type} [Fintype I] (μ : Fin t → ℕ)
    (z : ContentVector I μ) (i : Fin t) :
    wordLie i i (wordContentInclude μ z) = (μ i : ℂ) • wordContentInclude μ z := by
  apply PiLp.ext
  intro w
  rw [wordLie_diagonal_apply]
  change (colouringContent w i : ℂ) * (if h : colouringContent w = μ then z ⟨w,congrFun h⟩ else 0) =
    (μ i : ℂ) * (if h : colouringContent w = μ then z ⟨w,congrFun h⟩ else 0)
  by_cases h : colouringContent w = μ
  · rw [congrFun h]
  · rw [dite_eq_right h,mul_zero,mul_zero]

private theorem wordContentInclude_upperLie {I : Type} [Fintype I] (μ : Fin t → ℕ)
    (z : ↥(space I μ).toSubmodule) {i j : Fin t} (hij : i < j) :
    wordLie i j (wordContentInclude μ z.val) = 0 := by
  apply wordLie_zero_of_wordShear_fixes hij.ne
  intro c
  let A := wordShear i j c
  have hA : A.IsUpperTriangular := by
    intro p q hpq
    change q < p at hpq
    change wordShear i j c p q = 0
    rw [wordShear_eq_one_add_single]
    have hne : ¬ (i = p ∧ j = q) := by
      rintro ⟨rfl,rfl⟩
      exact (lt_asymm hij hpq).elim
    simp [Matrix.single, hpq.ne.symm, hne]
  have hDiag (p : Fin t) : A p p = 1 := by
    change wordShear i j c p p = 1
    rw [wordShear_eq_one_add_single]
    have hne : ¬ (i = p ∧ j = p) := fun h => hij.ne (h.1.trans h.2.symm)
    simp [Matrix.single,hne]
  apply PiLp.ext
  intro w
  rw [wordEuclideanAction_apply]
  let F (u : PositionColourings I (Fin t)) := wordContentInclude μ z.val u * colourChangeKernel A w u
  change (∑ u, F u) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u => colouringContent u = μ) F]
  have hz : (∑ u : {u : PositionColourings I (Fin t) // colouringContent u ≠ μ}, F u.val) = 0 := by
    apply sum_eq_zero
    intro u _
    change (if h : colouringContent u.val = μ then z.val ⟨u.val,congrFun h⟩ else 0) * _ = _
    rw [dite_eq_right u.property,zero_mul]
  rw [hz,add_zero]
  let e : {w : PositionColourings I (Fin t) // colouringContent w = μ} ≃ ContentColourings I (Fin t) μ :=
    ⟨fun w => ⟨w.val,congrFun w.property⟩,fun w => ⟨w.val,funext w.property⟩,fun _ => rfl,fun _ => rfl⟩
  have he : (∑ u : {u : PositionColourings I (Fin t) // colouringContent u = μ}, F u.val) =
      ∑ u : ContentColourings I (Fin t) μ, z.val u * colourChangeKernel A w u.val :=
    Fintype.sum_equiv e _ _ (fun u => by
      change (if h : colouringContent u.val = μ then z.val ⟨u.val,congrFun h⟩ else 0) * _ = _
      rw [dite_eq_left u.property]
      rfl)
  rw [he]
  exact upperFixed_of_mem_highest z.property A hA hDiag w

def sectionClosedRows (P : (Fin v → ℕ) → Prop) (n : ℕ) :
    Submodule ℂ (TailSupport (Fin v × Fin a) n → WordEuclidean (Fin n) t) :=
  (wordClosedRows P).comap assembleTailSections

private theorem sectionClosedRows_stable (P : (Fin v → ℕ) → Prop) (n : ℕ)
    (A : Matrix (Fin t) (Fin t) ℂ) (y : TailSupport (Fin v × Fin a) n → WordEuclidean (Fin n) t)
    (hy : y ∈ sectionClosedRows P n) :
    (fun s => wordEuclideanAction A (y s)) ∈ sectionClosedRows P n := by
  change assembleTailSections (fun s => wordEuclideanAction A (y s)) ∈ wordClosedRows P
  rw [assembleTailSections_matrix]
  exact wordClosedRows_tailMatrix hy A

private theorem assembleTailSections_injective (n : ℕ) :
    Function.Injective (assembleTailSections (I := Fin v × Fin a) (t := t) (n := n)) := by
  intro y z h
  funext s
  exact (wordTailSection_assemble y s).symm.trans
    ((congrArg (wordTailSection s) h).trans (wordTailSection_assemble z s))

private theorem wordContentInclude_injective (n : ℕ) (μ : Fin t → ℕ) :
    Function.Injective (wordContentInclude (I := Fin n) μ) := by
  intro y z h
  ext w : 1
  have he := congrArg (fun q : WordEuclidean (Fin n) t => q w.val) h
  change (if hw : colouringContent w.val = μ then y ⟨w.val,congrFun hw⟩ else 0) =
    if hw : colouringContent w.val = μ then z ⟨w.val,congrFun hw⟩ else 0 at he
  simp only [dite_eq_left (funext w.property)] at he
  have hw : (⟨w.val,congrFun (funext w.property)⟩ : ContentColourings (Fin n) (Fin t) μ) = w :=
    Subtype.ext rfl
  rwa [hw] at he

theorem wordNaturalWeight_finrank_grid (P : (Fin v → ℕ) → Prop) (n : ℕ)
    (μ : Fin t → ℕ) (hμ : ∑ i, μ i = n) :
    Module.finrank ℂ (wordNaturalWeight (sectionClosedRows (a := a) P n) μ) =
      Module.finrank ℂ (wordClosedWeightRows (a := a) P μ) := by
  let U := wordNaturalWeight (sectionClosedRows (a := a) P n) μ
  let A : (TailSupport (Fin v × Fin a) n → ContentVector (Fin n) μ) →ₗ[ℂ] GridWords v a t :=
    assembleTailSections.comp (pointwiseLinear (wordContentInclude μ))
  let f : U →ₗ[ℂ] ↥(wordClosedWeightRows (a := a) P μ) :=
    A.restrict (fun y hy => ⟨hy,fun i => by
      change wordLie i.succ i.succ (assembleTailSections (fun s => wordContentInclude μ (y s))) = _
      rw [← assembleTailSections_wordLie]
      simp_rw [wordContentInclude_diag]
      change assembleTailSections ((μ i : ℂ) • fun s => wordContentInclude μ (y s)) = _
      exact map_smul _ _ _⟩)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have he := assembleTailSections_injective n (congrArg Subtype.val h)
    exact funext (fun s => wordContentInclude_injective n μ (congrFun he s))
  have hs : Function.Surjective f := by
    intro z
    let y (s : TailSupport (Fin v × Fin a) n) := wordContentVector μ (wordTailSection s z.val)
    have hsection (s : TailSupport (Fin v × Fin a) n) : wordContentInclude μ (y s) = wordTailSection s z.val := by
      apply wordContentInclude_wordContentVector
      apply wordDiag_action
      intro i
      rw [← wordTailSection_wordLie,z.property.2 i,map_smul]
    have hA : A y = z.val := by
      change assembleTailSections (fun s => wordContentInclude μ (y s)) = _
      simp_rw [hsection]
      exact assembleTailSections_section z.val (gridTailDiag_support μ z.property.2 hμ)
    exact ⟨⟨y,show A y ∈ wordClosedRows P from hA.symm ▸ z.property.1⟩,Subtype.ext hA⟩
  exact (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq

theorem naturalHighest_finrank_grid (P : (Fin v → ℕ) → Prop) (n : ℕ)
    (μ : Fin t → ℕ) (hμ : ∑ i, μ i = n) :
    Module.finrank ℂ (naturalHighestSubspace μ (wordNaturalWeight (sectionClosedRows (a := a) P n) μ)) =
      Module.finrank ℂ (wordClosedHighestRows (a := a) P μ) := by
  let U := naturalHighestSubspace μ (wordNaturalWeight (sectionClosedRows (a := a) P n) μ)
  let A : (TailSupport (Fin v × Fin a) n → ↥(space (Fin n) μ).toSubmodule) →ₗ[ℂ] GridWords v a t :=
    assembleTailSections.comp (pointwiseLinear ((wordContentInclude μ).comp (incl (Fin n) μ).toLinearMap))
  let f : U →ₗ[ℂ] ↥(wordClosedHighestRows (a := a) P μ) :=
    A.restrict (fun y hy => ⟨hy,⟨fun i => by
      change wordLie i.succ i.succ (assembleTailSections (fun s => wordContentInclude μ (y s).val)) = _
      rw [← assembleTailSections_wordLie]
      simp_rw [wordContentInclude_diag]
      change assembleTailSections ((μ i : ℂ) • fun s => wordContentInclude μ (y s).val) = _
      exact map_smul _ _ _,fun i j hij => by
      change wordLie i.succ j.succ (assembleTailSections (fun s => wordContentInclude μ (y s).val)) = _
      rw [← assembleTailSections_wordLie]
      simp_rw [wordContentInclude_upperLie _ _ hij]
      exact map_zero _⟩⟩)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have he := assembleTailSections_injective n (congrArg Subtype.val h)
    exact funext (fun s => Subtype.ext (wordContentInclude_injective n μ (congrFun he s)))
  have hs : Function.Surjective f := by
    intro z
    have hD (s : TailSupport (Fin v × Fin a) n) (x : Fin t → ℂ) :
        wordEuclideanAction (Matrix.diagonal x) (wordTailSection s z.val) =
          columnCharacter μ x • wordTailSection s z.val := by
      apply wordDiag_action
      intro i
      rw [← wordTailSection_wordLie,z.property.2.1 i,map_smul]
    let y (s : TailSupport (Fin v × Fin a) n) : ↥(space (Fin n) μ).toSubmodule :=
      ⟨wordContentVector μ (wordTailSection s z.val), wordContentVector_mem_highest _ _ (hD s) (by
        apply wordEuclideanAction_upper_of_wordLie_zero
        intro i j hij
        rw [← wordTailSection_wordLie,z.property.2.2 i j hij,map_zero])⟩
    have hsection (s : TailSupport (Fin v × Fin a) n) : wordContentInclude μ (y s).val = wordTailSection s z.val :=
      wordContentInclude_wordContentVector _ _ (hD s)
    have hA : A y = z.val := by
      change assembleTailSections (fun s => wordContentInclude μ (y s).val) = _
      simp_rw [hsection]
      exact assembleTailSections_section z.val (gridTailDiag_support μ z.property.2.1 hμ)
    exact ⟨⟨y,show A y ∈ wordClosedRows P from hA.symm ▸ z.property.1⟩,Subtype.ext hA⟩
  exact (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq

/-- The highest closed-row multiplicity is the Weyl extraction of the actual weight polynomial. -/
theorem wordClosedHighestRows_finrank_coeff (P : (Fin v → ℕ) → Prop)
    (μ : Fin t → ℕ) (hμ : Antitone μ) (p : MvPolynomial (Fin t) ℤ)
    (hp : ∀ ν : Fin t → ℕ, (∑ i, ν i) = ∑ i, μ i →
      (Module.finrank ℂ (wordClosedWeightRows (a := a) P ν) : ℤ) = p.coeff (stripExponent ν)) :
    (Module.finrank ℂ (wordClosedHighestRows (a := a) P μ) : ℤ) =
      (p * stripAlternant (weightStaircase t)).coeff (stripExponent (fun i => μ i + weightStaircase t i)) := by
  let n := ∑ i, μ i
  let U := sectionClosedRows (a := a) (t := t) P n
  rw [← naturalHighest_finrank_grid P n μ rfl]
  exact naturalHighest_finrank_eq_coeff μ hμ (Fintype.card_fin n).symm
    (wordNaturalWeight U) (wordNaturalWeight_natural U (sectionClosedRows_stable P n)) p
    (fun ν hν => by rw [wordNaturalWeight_finrank_grid _ _ _ hν, hp ν hν])

end
end Foulkes.FixedScale.Parts
