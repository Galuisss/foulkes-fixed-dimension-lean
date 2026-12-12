import Foulkes.Parts.LeadingWordRange

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {n t d B : ℕ}

abbrev LeadingHighestProduct (d B : ℕ) (l : Fin t → ℕ) :=
  ∀ c : LeadingProfile B, ↥(subgroupHighest (LeadingGroup d c) l)

def leadingHighestInclude (d B : ℕ) (l : Fin t → ℕ) :
    LeadingHighestProduct d B l →ₗ[ℂ] LeadingWordSpace t d B where
  toFun v := WithLp.toLp 2 (fun c => wordContentInclude l (v c).val.val)
  map_add' v w := by
    apply PiLp.ext
    intro c
    exact map_add (wordContentInclude l) (v c).val.val (w c).val.val
  map_smul' z v := by
    apply PiLp.ext
    intro c
    exact map_smul (wordContentInclude l) z (v c).val.val

/-- A highest vector in the image of profiled words has a highest lift,
in the same weight, fixed by all of its position groups. -/
theorem leadingWordEval_highest_mem_range (l : Fin t → ℕ) (q : LeadingRowTarget n t)
    (hq : q ∈ (leadingWordEval n t d B).range)
    (hDiag : ∀ z : Fin t → ℂ, splitColumnAction n (Matrix.diagonal z) q = columnCharacter l z • q)
    (hUpper : ∀ A : Matrix (Fin t) (Fin t) ℂ, A.IsUpperTriangular → (∀ j, A j j = 1) →
      splitColumnAction n A q = q) :
    q ∈ ((leadingWordEval n t d B).comp (leadingHighestInclude d B l)).range := by
  let s : Set (LeadingOperators t d B) :=
    {a | a.elim (fun A => (A.IsUpperTriangular ∧ ∀ j, A j j = 1) ∨ ∃ z, A = Matrix.diagonal z)
      (fun _ => True)}
  let χ (a : LeadingOperators t d B) : ℂ := a.elim (fun A => columnCharacter l A.diag) (fun _ => 1)
  have hEig (a : LeadingOperators t d B) (ha : a ∈ s) : leadingTargetOperator n a q = χ a • q := by
    cases a with
    | inl A =>
      change splitColumnAction n A q = columnCharacter l A.diag • q
      change (A.IsUpperTriangular ∧ ∀ j, A j j = 1) ∨ ∃ z, A = Matrix.diagonal z at ha
      rcases ha with ⟨hA,hd⟩ | ⟨z,rfl⟩
      · rw [hUpper A hA hd]
        simp [columnCharacter, Matrix.diag, hd]
      · simpa only [Matrix.diag_diagonal] using hDiag z
    | inr g =>
      change q = (1 : ℂ) • q
      rw [one_smul]
  obtain ⟨v,hv,hfix⟩ := exists_eigen_preimage_of_inner
    (leadingWordEval n t d B) leadingOperator (leadingTargetOperator n) leadingOperatorAdj
    leadingWordEval_equivariant leadingOperator_inner_adjoint s χ q hq hEig
  have hD (c : LeadingProfile B) (z : Fin t → ℂ) :
      wordEuclideanAction (Matrix.diagonal z) (v c) = columnCharacter l z • v c := by
    have he := congrArg (fun v : LeadingWordSpace t d B => v c)
      (hfix (Sum.inl (Matrix.diagonal z)) (Or.inr ⟨z,rfl⟩))
    change wordEuclideanAction (Matrix.diagonal z) (v c) = columnCharacter l (Matrix.diagonal z).diag • v c at he
    simpa only [Matrix.diag_diagonal] using he
  have hU (c : LeadingProfile B) (A : Matrix (Fin t) (Fin t) ℂ) (hA : A.IsUpperTriangular)
      (hd : ∀ j, A j j = 1) : wordEuclideanAction A (v c) = v c := by
    have he := congrArg (fun v : LeadingWordSpace t d B => v c) (hfix (Sum.inl A) (Or.inl ⟨hA,hd⟩))
    change wordEuclideanAction A (v c) = columnCharacter l A.diag • v c at he
    simpa [columnCharacter, Matrix.diag, hd] using he
  have hG (c : LeadingProfile B) (g : LeadingGroup d c) : wordEuclideanPerm g.val (v c) = v c := by
    let G : ∀ c : LeadingProfile B, LeadingGroup d c := Function.update (fun _ => 1) c g
    have he := congrArg (fun v : LeadingWordSpace t d B => v c) (hfix (Sum.inr G) trivial)
    change wordEuclideanPerm (G c).val (v c) = (1 : ℂ) • v c at he
    simpa only [G, Function.update_self, one_smul] using he
  let w (c : LeadingProfile B) : ↥(space (LeadingSlots d c) l).toSubmodule :=
    ⟨wordContentVector l (v c),wordContentVector_mem_highest (v c) l (hD c) (hU c)⟩
  let u : LeadingHighestProduct d B l :=
    fun c => ⟨w c,fun g => Subtype.ext (wordContentVector_fixed (LeadingGroup d c) (v c) l (hG c) g)⟩
  refine ⟨u,?_⟩
  have hEq : leadingHighestInclude d B l u = v := by
    apply PiLp.ext
    intro c
    change wordContentInclude l (wordContentVector l (v c)) = v c
    exact wordContentInclude_wordContentVector (v c) l (hD c)
  change leadingWordEval n t d B (leadingHighestInclude d B l u) = q
  rw [hEq, hv]

end
end Foulkes.FixedScale.Parts
