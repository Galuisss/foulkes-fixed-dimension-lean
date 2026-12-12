import Foulkes.Parts.NaturalHighestDimension
import Foulkes.Parts.PolynomialSubspace
import Foulkes.Parts.WordWeight

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Representation OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] {t : ℕ}

def wordWeightProject (l : Fin t → ℕ) (v : WordEuclidean I t) : WordEuclidean I t :=
  wordContentInclude l (wordContentVector l v)

theorem wordWeightProject_apply (l : Fin t → ℕ) (v : WordEuclidean I t)
    (w : PositionColourings I (Fin t)) :
    wordWeightProject l v w = if colouringContent w = l then v w else 0 := by
  change (if h : colouringContent w = l then wordContentVector l v ⟨w,congrFun h⟩ else 0) = _
  by_cases h : colouringContent w = l
  · rw [dite_eq_left h,ite_eq_left h]
    rfl
  · rw [dite_eq_right h,ite_eq_right h]

omit [Fintype D] in
/-- A subspace stable under all color substitutions is stable under its weight projections. -/
theorem wordWeightProject_mem (U : Submodule ℂ (D → WordEuclidean I t))
    (hStable : ∀ A : Matrix (Fin t) (Fin t) ℂ, ∀ v ∈ U, (fun d => wordEuclideanAction A (v d)) ∈ U)
    (v : D → WordEuclidean I t) (hv : v ∈ U) (l : Fin t → ℕ) :
    (fun d => wordWeightProject l (v d)) ∈ U := by
  let seen := (univ : Finset (PositionColourings I (Fin t))).image (fun w => stripExponent (colouringContent w))
  let c (e : Fin t →₀ ℕ) (d : D) := wordWeightProject (fun i => e i) (v d)
  have htest (z : Fin t → ℂ) : (∑ e ∈ seen, (e.prod fun i n => z i ^ n) • c e) ∈ U := by
    have he : (∑ e ∈ seen, (e.prod fun i n => z i ^ n) • c e) =
        fun d => wordEuclideanAction (Matrix.diagonal z) (v d) := by
      funext d
      apply PiLp.ext
      intro w
      simp only [Finset.sum_apply,WithLp.ofLp_sum,Pi.smul_apply,wordEuclideanAction_diagonal]
      change (∑ e ∈ seen, (e.prod fun i n => z i ^ n) * wordWeightProject (fun i => e i) (v d) w) = _
      let e₀ := stripExponent (colouringContent w)
      have hInside : e₀ ∈ seen := mem_image.2 ⟨w,mem_univ _,rfl⟩
      rw [sum_eq_single_of_mem e₀ hInside]
      · have he₀ : (fun i => e₀ i) = colouringContent w := funext (stripExponent_apply _)
        rw [wordWeightProject_apply,ite_eq_left he₀.symm,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [columnCharacter,e₀,stripExponent_apply]
      · intro e _ he
        rw [wordWeightProject_apply,ite_eq_right, mul_zero]
        intro h
        exact he (Finsupp.ext (fun i => (congrFun h i).symm.trans (stripExponent_apply (colouringContent w) i).symm))
    rw [he]
    exact hStable _ _ hv
  by_cases hl : stripExponent l ∈ seen
  · have he := coefficient_mem_of_evaluations_mem U seen c htest hl
    have hsl : (fun i => stripExponent l i) = l := funext (stripExponent_apply _)
    change (fun d => wordWeightProject (fun i => stripExponent l i) (v d)) ∈ U at he
    rwa [hsl] at he
  · have hz : (fun d => wordWeightProject l (v d)) = 0 := by
      funext d
      apply PiLp.ext
      intro w
      have hw : colouringContent w ≠ l := fun h => hl (mem_image.2 ⟨w,mem_univ _,congrArg stripExponent h⟩)
      rw [wordWeightProject_apply,ite_eq_right hw]
      rfl
    rw [hz]
    exact U.zero_mem

private theorem wordContentVector_matrix (A : Matrix (Fin t) (Fin t) ℂ) (l m : Fin t → ℕ)
    (v : ContentVector I l) :
    wordContentVector m (wordEuclideanAction A (wordContentInclude l v)) = colourChangeMap A l m v := by
  ext u : 1
  change wordEuclideanAction A (wordContentInclude l v) u.val = _
  rw [wordEuclideanAction_apply,colourChangeMap_apply]
  let F (w : PositionColourings I (Fin t)) := wordContentInclude l v w * colourChangeKernel A u.val w
  change (∑ w, F w) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => colouringContent w = l) F]
  have hz : (∑ w : {w : PositionColourings I (Fin t) // colouringContent w ≠ l}, F w.val) = 0 := by
    apply sum_eq_zero
    intro w _
    change (if h : colouringContent w.val = l then v ⟨w.val,congrFun h⟩ else 0) * _ = _
    rw [dite_eq_right w.property,zero_mul]
  rw [hz,add_zero]
  let e : {w : PositionColourings I (Fin t) // colouringContent w = l} ≃
      ContentColourings I (Fin t) l :=
    ⟨fun w => ⟨w.val,congrFun w.property⟩,fun w => ⟨w.val,funext w.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact Fintype.sum_equiv e (fun w => F w.val) (fun w => v w * colourChangeKernel A u.val w.val)
    (fun w => by
      change (if h : colouringContent w.val = l then v ⟨w.val,congrFun h⟩ else 0) *
        colourChangeKernel A u.val w.val = _
      rw [dite_eq_left w.property]
      rfl)

def wordNaturalWeight (U : Submodule ℂ (D → WordEuclidean I t)) (l : Fin t → ℕ) :
    Submodule ℂ (D → ContentVector I l) :=
  U.comap (pointwiseLinear (wordContentInclude l))

theorem wordNaturalWeight_natural (U : Submodule ℂ (D → WordEuclidean I t))
    (hStable : ∀ A : Matrix (Fin t) (Fin t) ℂ, ∀ v ∈ U, (fun d => wordEuclideanAction A (v d)) ∈ U)
    (l m : Fin t → ℕ) (f : IntertwiningMap (Y I l) (Y I m))
    (v : D → ContentVector I l) (hv : v ∈ wordNaturalWeight U l) :
    (fun d => f (v d)) ∈ wordNaturalWeight U m := by
  apply wordIntertwiner_mem_of_colourChange_mem _ _ _ f
  intro A
  have hw : (fun d => wordEuclideanAction A (wordContentInclude l (v d))) ∈ U := hStable _ _ hv
  have he := wordWeightProject_mem U hStable _ hw m
  change (fun d => wordContentInclude m (wordContentVector m (wordEuclideanAction A (wordContentInclude l (v d))))) ∈ U at he
  simp only [wordContentVector_matrix] at he
  exact he

end
end Foulkes.FixedScale.Parts
