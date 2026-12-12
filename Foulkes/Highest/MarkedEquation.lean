import Foulkes.Highest.MarkedProjection
import Foulkes.MarkedBinary.CoefficientGradient

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.MarkedBinary

noncomputable section

variable {a b q : ℕ}

abbrev MarkedWord (a b q : ℕ) (l : FormLetter q → ℕ) :=
  ContentColourings (Fin a × Fin b) (FormLetter q) l

abbrev MarkedWords (a b q : ℕ) (l : FormLetter q → ℕ) := MarkedWord a b q l →₀ ℂ

def rowPattern (w : Fin a × Fin b → FormLetter q) : Fin a → FormIndex q :=
  fun i => wordExponent (fun j => w (i,j))

private def profiles (a b q : ℕ) (l : FormLetter q → ℕ) : Finset (Fin a → FormIndex q) :=
  univ.image (fun w : MarkedWord a b q l => rowPattern w.val)

private def profileWord {l : FormLetter q → ℕ} (P : ↥(profiles a b q l)) : MarkedWord a b q l :=
  ((mem_image.1 P.property).choose)

private theorem profileWord_spec {l : FormLetter q → ℕ} (P : ↥(profiles a b q l)) :
    rowPattern (profileWord P).val = P.val := ((mem_image.1 P.property).choose_spec).2

theorem wordExponent_apply_eq_content {u : Fin b → FormLetter q} (j : FormLetter q) :
    wordExponent u j = colouringContent u j := by
  rw [colouringContent, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [wordExponent, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, sum_boole,
    Nat.cast_id]

private theorem rowPattern_sum (w : Fin a × Fin b → FormLetter q) (j : FormLetter q) :
    (∑ i, rowPattern w i j) = colouringContent w j := by
  simp only [rowPattern, wordExponent_apply_eq_content, colouringContent, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_filter, Fintype.sum_prod_type]

/-- The polynomial equation in form coefficients of a block invariant.
Choosing one word per ordered list of row contents accounts for the inner row symmetries. -/
def rowEquation (l : FormLetter q → ℕ) (v : MarkedWords a b q l) : Equation q :=
  ∑ P : ↥(profiles a b q l), C (v (profileWord P)) * ∏ i : Fin a, X (P.val i)

private theorem rowPattern_degree (w : Fin a × Fin b → FormLetter q) (i : Fin a) :
    (rowPattern w i).degree = b := by
  simp [rowPattern, wordExponent, map_sum]

theorem rowEquation_homogeneous (l : FormLetter q → ℕ) (v : MarkedWords a b q l) :
    (rowEquation l v).IsHomogeneous a := by
  refine IsHomogeneous.sum _ _ _ (fun P _ => ?_)
  have h : (∏ i : Fin a, X (P.val i) : Equation q).IsHomogeneous (∑ _ : Fin a, 1) :=
    IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X _ _
  simpa using (isHomogeneous_C (FormIndex q) (v (profileWord P))).mul h

theorem rowEquation_vars_word (l : FormLetter q → ℕ) (v : MarkedWords a b q l)
    {d : FormIndex q} (hd : d ∈ (rowEquation l v).vars) :
    ∃ w : MarkedWord a b q l, ∃ i : Fin a, v w ≠ 0 ∧ rowPattern w.val i = d := by
  unfold rowEquation at hd
  have hd' := vars_sum_subset _ _ hd
  obtain ⟨P, _, hP⟩ := mem_biUnion.1 hd'
  have hvP : v (profileWord P) ≠ 0 := by
    intro hz
    simp [hz] at hP
  have hh := vars_mul _ _ hP
  simp only [vars_C, empty_union] at hh
  obtain ⟨i, _, hi⟩ := mem_biUnion.1 (vars_prod (fun i : Fin a => (X (P.val i) : Equation q)) hh)
  rw [vars_X, mem_singleton] at hi
  exact ⟨profileWord P, i, hvP, (congrFun (profileWord_spec P) i).trans hi.symm⟩

theorem rowEquation_vars_degree (l : FormLetter q → ℕ) (v : MarkedWords a b q l) :
    ∀ d ∈ (rowEquation l v).vars, d.degree = b := by
  intro d hd
  obtain ⟨w,i,_,rfl⟩ := rowEquation_vars_word l v hd
  exact rowPattern_degree _ _

theorem rowEquation_marker_homogeneous (l : FormLetter q → ℕ) (v : MarkedWords a b q l) (j : Fin q) :
    (rowEquation l v).IsWeightedHomogeneous (coefficientMarkerWeight j) (l (.inr j)) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun P _ => ?_
  have h : (∏ i : Fin a, X (P.val i) : Equation q).IsWeightedHomogeneous (coefficientMarkerWeight j)
      (∑ i : Fin a, P.val i (.inr j)) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ => isWeightedHomogeneous_X _ _ _
  have hs : (∑ i : Fin a, P.val i (.inr j)) = l (.inr j) := by
    rw [← profileWord_spec P, rowPattern_sum]
    exact (profileWord P).property _
  simpa only [zero_add, hs] using (isWeightedHomogeneous_C (coefficientMarkerWeight j) _).mul h

/-- The monomial obtained by evaluating the word at the column input forms. -/
def columnMonomial (w : Fin a × Fin b → FormLetter q) : FactorPolynomial b q :=
  ∏ i : Fin a, ∏ j : Fin b, X (factorOccurrence j (w (i,j)))

def columnEvaluation (l : FormLetter q → ℕ) (v : MarkedWords a b q l) : FactorPolynomial b q :=
  ∑ w : MarkedWord a b q l, C (v w) * columnMonomial w.val

private theorem exists_perm_of_same_fibres {J D : Type} [Fintype J] (u v : J → D)
    (h : colouringContent u = colouringContent v) : ∃ σ : Equiv.Perm J, ∀ j, v (σ j) = u j := by
  let E (d : D) : {j : J // u j = d} ≃ {j : J // v j = d} :=
    Fintype.equivOfCardEq (by simpa only [colouringContent, Nat.card_eq_fintype_card] using congrFun h d)
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

private theorem exists_grid_smul_of_pattern_eq {l : FormLetter q → ℕ} (w u : MarkedWord a b q l)
    (σ : Equiv.Perm (Fin a)) (hs : ∀ i, rowPattern u.val (σ i) = rowPattern w.val i) :
    ∃ g : gridBlockGroup a b, g.val • w = u := by
  have hτ (i : Fin a) : ∃ τ : Equiv.Perm (Fin b), ∀ j, u.val (σ i, τ j) = w.val (i,j) := by
    apply exists_perm_of_same_fibres (fun j : Fin b => w.val (i,j)) (fun j : Fin b => u.val (σ i,j))
    funext c
    simpa only [rowPattern, wordExponent_apply_eq_content] using congrArg (fun d : FormIndex q => d c) (hs i).symm
  choose τ hτ using hτ
  let g : gridBlockGroup a b :=
    ⟨gridOuterPerm σ * gridInnerPerm τ, mul_mem (gridOuterPerm_mem σ) (gridInnerPerm_mem τ)⟩
  refine ⟨g, Subtype.ext ?_⟩
  funext p
  have he (p : Fin a × Fin b) : u.val (g.val p) = w.val p := hτ p.1 p.2
  change w.val (g.val.symm p) = u.val p
  simpa only [Equiv.apply_symm_apply] using (he (g.val.symm p)).symm

private theorem row_invariant_coeff {l : FormLetter q → ℕ} (v : MarkedWords a b q l)
    (hv : ∀ g : gridBlockGroup a b, youngPermutationRep _ _ l g.val v = v)
    (w u : MarkedWord a b q l) (σ : Equiv.Perm (Fin a))
    (hs : ∀ i, rowPattern u.val (σ i) = rowPattern w.val i) : v u = v w := by
  obtain ⟨g,rfl⟩ := exists_grid_smul_of_pattern_eq w u σ hs
  have he := congrArg (fun z : MarkedWords a b q l => z (g.val • w)) (hv g)
  change (Finsupp.mapDomain (g.val • ·) v) (g.val • w) = _ at he
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g.val)] at he
  exact he.symm

private theorem profile_coeff_expand {l : FormLetter q → ℕ} (P : ↥(profiles a b q l)) :
    (∏ i : Fin a, formalCoefficients b q (P.val i)) =
      ∑ w : MarkedWord a b q l, if rowPattern w.val = P.val then columnMonomial w.val else 0 := by
  let f (w : Fin a × Fin b → FormLetter q) := if rowPattern w = P.val then columnMonomial w else 0
  calc
    _ = ∑ u : Fin a → Fin b → FormLetter q,
        ∏ i, if wordExponent (u i) = P.val i then ∏ j, X (factorOccurrence j (u i j)) else 0 := by
      simp_rw [formalCoefficients_eq_sum]
      rw [Fintype.prod_sum]
    _ = ∑ w : Fin a × Fin b → FormLetter q, f w := by
      apply Fintype.sum_equiv (Equiv.curry (Fin a) (Fin b) (FormLetter q)).symm
      intro u
      let w := (Equiv.curry (Fin a) (Fin b) (FormLetter q)).symm u
      have he (i : Fin a) : wordExponent (u i) = rowPattern w i := rfl
      change _ = f w
      simp only [f]
      by_cases hp : rowPattern w = P.val
      · simp only [hp, he, ite_true]
        rfl
      · rw [ite_eq_right hp]
        obtain ⟨i,hi⟩ : ∃ i, rowPattern w i ≠ P.val i := by
          by_contra! h
          exact hp (funext h)
        exact prod_eq_zero (mem_univ i) (by rw [he, ite_eq_right hi])
    _ = ∑ w : MarkedWord a b q l, f w.val := by
      let s := (univ : Finset (Fin a × Fin b → FormLetter q)).filter
        (fun w => ∀ j, colouringContent w j = l j)
      rw [← sum_filter_of_ne (p := fun w => ∀ j, colouringContent w j = l j) (f := f) (by
        intro w _ hw j
        have he : rowPattern w = P.val := by
          by_contra hne
          exact hw (ite_eq_right hne)
        rw [← rowPattern_sum, he, ← profileWord_spec P, rowPattern_sum]
        exact (profileWord P).property j)]
      exact Finset.sum_subtype s (fun w => by simp [s]) f

/-- Restriction to a split form is evaluation on the columns of the same word grid. -/
theorem rowEquation_restrict {l : FormLetter q → ℕ} (v : MarkedWords a b q l)
    (hv : ∀ g : gridBlockGroup a b, youngPermutationRep _ _ l g.val v = v) :
    aeval (formalCoefficients b q) (rowEquation l v) = columnEvaluation l v := by
  unfold rowEquation columnEvaluation
  simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, map_prod, profile_coeff_expand, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  let P : ↥(profiles a b q l) := ⟨rowPattern w.val, mem_image.2 ⟨w,mem_univ _,rfl⟩⟩
  rw [sum_eq_single P]
  · have he : v (profileWord P) = v w := by
      apply row_invariant_coeff v hv w (profileWord P) 1
      intro i
      exact congrFun (profileWord_spec P) i
    simp [P, he]
  · intro Q _ hQP
    have he : rowPattern w.val ≠ Q.val := fun h => hQP (Subtype.ext h.symm)
    simp [he]
  · simp

private def rowMultisetExponent (p : Fin a → FormIndex q) : FormIndex q →₀ ℕ :=
  ∑ i, Finsupp.single (p i) 1

private theorem rowMultisetExponent_apply (p : Fin a → FormIndex q) (d : FormIndex q) :
    rowMultisetExponent p d = colouringContent p d := by
  rw [colouringContent, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [rowMultisetExponent, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    sum_boole, Nat.cast_id]

/-- A block-invariant vector is detected by its equation in the form coefficients. -/
theorem rowEquation_ne_zero {l : FormLetter q → ℕ} (v : MarkedWords a b q l)
    (hv : ∀ g : gridBlockGroup a b, youngPermutationRep _ _ l g.val v = v) (hn : v ≠ 0) :
    rowEquation l v ≠ 0 := by
  obtain ⟨w,hw⟩ : ∃ w, v w ≠ 0 := by
    by_contra! h
    exact hn (Finsupp.ext h)
  let P₀ : ↥(profiles a b q l) := ⟨rowPattern w.val, mem_image.2 ⟨w,mem_univ _,rfl⟩⟩
  let e := rowMultisetExponent (rowPattern w.val)
  have he (P : ↥(profiles a b q l)) (hP : rowMultisetExponent P.val = e) : v (profileWord P) = v w := by
    have hcontent : colouringContent (rowPattern w.val) = colouringContent P.val := by
      funext d
      rw [← rowMultisetExponent_apply, ← rowMultisetExponent_apply, hP]
    obtain ⟨σ,hσ⟩ := exists_perm_of_same_fibres _ _ hcontent
    exact row_invariant_coeff v hv w (profileWord P) σ
      (fun i => (congrFun (profileWord_spec P) (σ i)).trans (hσ i))
  intro hz
  have hh := congrArg (fun F : Equation q => F.coeff e) hz
  have hmon (P : ↥(profiles a b q l)) : (∏ i : Fin a, X (P.val i) : Equation q) =
      monomial (rowMultisetExponent P.val) 1 := by
    simp only [X, ← monomial_sum_one, rowMultisetExponent]
  simp only [rowEquation, coeff_sum, coeff_C_mul, hmon, coeff_monomial, mul_ite, mul_one, mul_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hh
  have hterm (P : ↥(profiles a b q l)) :
      (if rowMultisetExponent P.val = e then v (profileWord P) else 0) =
        if rowMultisetExponent P.val = e then v w else 0 := by
    split_ifs with hP
    · exact he P hP
    · rfl
  simp_rw [hterm] at hh
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hh
  have hP₀ : P₀ ∈ univ.filter (fun P : ↥(profiles a b q l) => rowMultisetExponent P.val = e) := by simp [P₀,e]
  have hcard := Finset.card_pos.2 ⟨P₀,hP₀⟩
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hcard.ne') hw) hh

end
end OAI.Problem346.FiniteCharacter.Highest
