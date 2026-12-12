import Foulkes.Highest.Space
import Foulkes.Highest.MarkedRecolour

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset Representation OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

/-- Coefficient of one word in the slotwise substitution of a second word. -/
def colourChangeKernel (A : Matrix (Fin t) (Fin t) ℂ)
    (u w : PositionColourings I (Fin t)) : ℂ := ∏ p, A (u p) (w p)

theorem colourChangeKernel_perm (A : Matrix (Fin t) (Fin t) ℂ)
    (g : Equiv.Perm I) (u w : PositionColourings I (Fin t)) :
    colourChangeKernel A (g • u) (g • w) = colourChangeKernel A u w :=
  Equiv.prod_comp g.symm (fun p => A (u p) (w p))

/-- The portion of a slotwise substitution between two prescribed contents. -/
def colourChangeMap (A : Matrix (Fin t) (Fin t) ℂ) (l m : Fin t → ℕ) :
    IntertwiningMap (Y I l) (Y I m) where
  toLinearMap := Finsupp.linearCombination ℂ fun w : ContentColourings I (Fin t) l =>
    (Finsupp.equivFunOnFinite.symm (fun u : ContentColourings I (Fin t) m =>
      colourChangeKernel A u.val w.val))
  isIntertwining' := fun g => by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext
    intro c
    ext u : 1
    obtain ⟨u,rfl⟩ := (MulAction.bijective g).surjective u
    let K (w : ContentColourings I (Fin t) l) : ContentColourings I (Fin t) m →₀ ℂ :=
      Finsupp.equivFunOnFinite.symm (fun z : ContentColourings I (Fin t) m => colourChangeKernel A z.val w.val)
    change (Finsupp.linearCombination ℂ K (Y I l g (Finsupp.single w c))) (g • u) =
      (Y I m g (Finsupp.linearCombination ℂ K (Finsupp.single w c))) (g • u)
    rw [permutationRep_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    change c * colourChangeKernel A (g • u.val) (g • w.val) = Finsupp.mapDomain (g • ·) (c • K w) (g • u)
    rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g), colourChangeKernel_perm]
    rfl

theorem colourChangeMap_apply (A : Matrix (Fin t) (Fin t) ℂ) (l m : Fin t → ℕ)
    (v : ContentColourings I (Fin t) l →₀ ℂ) (u : ContentColourings I (Fin t) m) :
    colourChangeMap A l m v u = ∑ w : ContentColourings I (Fin t) l, v w * colourChangeKernel A u.val w.val := by
  let K (w : ContentColourings I (Fin t) l) : ContentColourings I (Fin t) m →₀ ℂ :=
    Finsupp.equivFunOnFinite.symm (fun z : ContentColourings I (Fin t) m => colourChangeKernel A z.val w.val)
  change Finsupp.linearCombination ℂ K v u = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype v (fun w c => c • K w) (fun _ => zero_smul _ _),
    Finsupp.finsetSum_apply]
  rfl

theorem level_colouringContent (u : PositionColourings I (Fin t)) :
    level (colouringContent u) = ∑ p, (u p).val := by
  unfold level
  rw [← Fintype.sum_fiberwise u (fun p : I => (u p).val)]
  apply sum_congr rfl
  intro i _
  have hi (p : {p : I // u p = i}) : (u p.val).val = i.val := congrArg Fin.val p.property
  simp only [hi, colouringContent, sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact mul_comm _ _

theorem colouringContent_total (u : PositionColourings I (Fin t)) :
    (∑ j, colouringContent u j) = Fintype.card I := by
  simp only [colouringContent, Nat.card_eq_fintype_card, ← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv u)

private theorem colourChangeKernel_diagonal (A : Matrix (Fin t) (Fin t) ℂ)
    (hA : A.IsUpperTriangular) (hd : ∀ j, A j j = 1)
    (u w : PositionColourings I (Fin t))
    (h : level (colouringContent w) ≤ level (colouringContent u)) :
    colourChangeKernel A u w = if u = w then 1 else 0 := by
  by_cases he : u = w
  · subst w
    simp [colourChangeKernel, hd]
  · rw [ite_eq_right he]
    obtain ⟨p,hp⟩ : ∃ p, w p < u p := by
      by_contra! hh
      have hle : ∀ p : I, (u p).val ≤ (w p).val := fun p => hh p
      have hsum : (∑ p, (w p).val) ≤ ∑ p, (u p).val := by
        rwa [← level_colouringContent, ← level_colouringContent]
      apply he
      funext p
      apply Fin.ext
      apply le_antisymm (hle p)
      by_contra! hp
      have hlt := sum_lt_sum (fun q _ => hle q) ⟨p,mem_univ p,hp⟩
      exact (not_lt_of_ge hsum) hlt
    exact prod_eq_zero (mem_univ p) (hA hp)

/-- Highest words are fixed by unit upper-triangular substitutions. -/
theorem upperUnitriangular_fixes_highest (A : Matrix (Fin t) (Fin t) ℂ)
    (hA : A.IsUpperTriangular) (hd : ∀ j, A j j = 1)
    {l : Fin t → ℕ} (v : ContentColourings I (Fin t) l →₀ ℂ) (hv : v ∈ (space I l).toSubmodule)
    (u : PositionColourings I (Fin t)) :
    (∑ w : ContentColourings I (Fin t) l, v w * colourChangeKernel A u w.val) =
      if hu : colouringContent u = l then v ⟨u,congrFun hu⟩ else 0 := by
  let m := colouringContent u
  by_cases hsmall : level m < level l
  · by_cases h : Nonempty (ContentColourings I (Fin t) l)
    · obtain ⟨w⟩ := h
      have htot : (∑ i, m i) = ∑ i, l i := by
        rw [← funext w.property, colouringContent_total u, colouringContent_total w.val]
      have hh := hv m htot hsmall (colourChangeMap A l m)
      let u' : ContentColourings I (Fin t) m := ⟨u,fun _ => rfl⟩
      have hzero : colourChangeMap A l m v u' = 0 :=
        congrArg (fun z : ContentColourings I (Fin t) m →₀ ℂ => z u') hh
      rw [dite_eq_right (fun e => hsmall.ne (congrArg level e))]
      exact (colourChangeMap_apply A l m v u').symm.trans hzero
    · have hx : ¬ colouringContent u = l := fun e => hsmall.ne (congrArg level e)
      rw [dite_eq_right hx]
      exact sum_eq_zero fun w _ => (h ⟨w⟩).elim
  · have hk (w : ContentColourings I (Fin t) l) :
        colourChangeKernel A u w.val = if u = w.val then 1 else 0 :=
      colourChangeKernel_diagonal A hA hd u w.val (by rw [funext w.property]; exact le_of_not_gt hsmall)
    simp_rw [hk, mul_ite, mul_one, mul_zero]
    split_ifs with hu
    · let w₀ : ContentColourings I (Fin t) l := ⟨u,congrFun hu⟩
      rw [sum_eq_single w₀]
      · simp [w₀]
      · intro w _ hw
        rw [ite_eq_right (fun e => hw (Subtype.ext e.symm))]
      · simp
    · exact sum_eq_zero fun w _ => ite_eq_right
        (fun (e : u = w.val) => hu (congrArg colouringContent e |>.trans (funext w.property)))

end
end Foulkes.FixedScale.Parts
