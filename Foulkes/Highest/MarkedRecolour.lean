import Foulkes.Highest.MarkedProjection

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset

noncomputable section

variable {I C D : Type} [Fintype I] [Fintype D]

theorem colouringContent_count {C : Type} (w : I → C) (c : C) :
    colouringContent w c = ∑ i, if w i = c then (1 : ℕ) else 0 := by
  rw [colouringContent, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

theorem colouringContent_merge (π : D → C) (w : I → D) (c : C) :
    colouringContent (π ∘ w) c = ∑ d, if π d = c then colouringContent w d else 0 := by
  simp only [colouringContent_count, Function.comp_apply]
  calc
    _ = ∑ i : I, ∑ d : D, if π d = c then (if w i = d then (1 : ℕ) else 0) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single (w i)]
      · simp
      · intro d _ hd
        simp [Ne.symm hd]
      · simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      by_cases h : π d = c <;> simp [h]

/-- A refinement specifies the total content of all colours above each merged colour. -/
def ContentRefines (π : D → C) (k : D → ℕ) (l : C → ℕ) : Prop :=
  ∀ c, (∑ d : D, if π d = c then k d else 0) = l c

def mergeWord {π : D → C} {k : D → ℕ} {l : C → ℕ} (h : ContentRefines π k l)
    (w : ContentColourings I D k) : ContentColourings I C l :=
  ⟨π ∘ w.val, fun c => by rw [colouringContent_merge]; simp_rw [w.property]; exact h c⟩

@[simp] theorem mergeWord_smul {π : D → C} {k : D → ℕ} {l : C → ℕ}
    (h : ContentRefines π k l) (g : Equiv.Perm I) (w : ContentColourings I D k) :
    mergeWord h (g • w) = g • mergeWord h w := rfl

private def baseColourFibre (k : D → ℕ) (d : D) :
    {p : (Σ d, Fin (k d)) // p.1 = d} ≃ Fin (k d) where
  toFun p := p.property ▸ p.val.2
  invFun i := ⟨⟨d,i⟩,rfl⟩
  left_inv := by rintro ⟨⟨i,j⟩,hy⟩; cases hy; rfl
  right_inv _ := rfl

/-- Every coarse word admits a refinement of its specified content. -/
theorem mergeWord_surjective {π : D → C} {k : D → ℕ} {l : C → ℕ} (h : ContentRefines π k l) :
    Function.Surjective (mergeWord (I := I) h) := by
  intro w
  let J := Σ d : D, Fin (k d)
  let u : J → D := Sigma.fst
  have hu (d : D) : colouringContent u d = k d := by
    exact (Nat.card_congr (baseColourFibre k d)).trans (by simp)
  have hmerge (c : C) : colouringContent (π ∘ u) c = colouringContent w.val c := by
    rw [colouringContent_merge, w.property]
    simp_rw [hu]
    exact h c
  let e (c : C) : {p : I // w.val p = c} ≃ {p : J // (π ∘ u) p = c} :=
    Fintype.equivOfCardEq (by simpa only [colouringContent, Nat.card_eq_fintype_card] using (hmerge c).symm)
  let E : I ≃ J := Equiv.ofFiberEquiv e
  have hcolour (d : D) : colouringContent (u ∘ E) d = k d :=
    (Nat.card_congr (E.subtypeEquiv (fun _ => Iff.rfl))).trans (hu d)
  refine ⟨⟨u ∘ E, hcolour⟩, Subtype.ext ?_⟩
  funext p
  exact Equiv.ofFiberEquiv_map e p

/-- Polarization pulls word coefficients back along the merging of colours. -/
def refineWords {π : D → C} {k : D → ℕ} {l : C → ℕ} (h : ContentRefines π k l) :
    (ContentColourings I C l →₀ ℂ) →ₗ[ℂ] (ContentColourings I D k →₀ ℂ) :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ (ContentColourings I D k)).symm.toLinearMap.comp
    (LinearMap.pi fun w => Finsupp.lapply (mergeWord h w))

@[simp] theorem refineWords_apply {π : D → C} {k : D → ℕ} {l : C → ℕ} (h : ContentRefines π k l)
    (v : ContentColourings I C l →₀ ℂ) (w : ContentColourings I D k) :
    refineWords h v w = v (mergeWord h w) := rfl

theorem refineWords_injective {π : D → C} {k : D → ℕ} {l : C → ℕ} (h : ContentRefines π k l) :
    Function.Injective (refineWords (I := I) h) := by
  intro v t hv
  ext w : 1
  obtain ⟨u,rfl⟩ := mergeWord_surjective h w
  exact congrArg (fun z : ContentColourings I D k →₀ ℂ => z u) hv

omit [Fintype I] in
private theorem permutationRep_apply_smul {C : Type} {l : C → ℕ} (g : Equiv.Perm I)
    (v : ContentColourings I C l →₀ ℂ) (w : ContentColourings I C l) :
    youngPermutationRep I C l g v (g • w) = v w := by
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) v w

theorem refineWords_equivariant {π : D → C} {k : D → ℕ} {l : C → ℕ} (h : ContentRefines π k l)
    (g : Equiv.Perm I) (v : ContentColourings I C l →₀ ℂ) :
    refineWords h (youngPermutationRep I C l g v) = youngPermutationRep I D k g (refineWords h v) := by
  ext w : 1
  obtain ⟨u,rfl⟩ := (MulAction.bijective g).surjective w
  rw [refineWords_apply, mergeWord_smul, permutationRep_apply_smul, permutationRep_apply_smul,
    refineWords_apply]

theorem refineWords_columnAverage {a b : ℕ} {π : D → C} {k : D → ℕ} {l : C → ℕ}
    (h : ContentRefines π k l) (v : ContentColourings (Fin a × Fin b) C l →₀ ℂ) :
    refineWords h (columnAverage a b l v) = columnAverage a b k (refineWords h v) := by
  simp only [columnAverage_apply, map_sum, refineWords_equivariant]

end
end OAI.Problem346.FiniteCharacter.Highest
