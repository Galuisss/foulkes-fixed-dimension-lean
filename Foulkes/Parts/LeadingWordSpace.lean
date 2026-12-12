import Foulkes.Parts.LeadingProfileEquivariant
import Foulkes.Parts.WordWeight
import Foulkes.Parts.InvariantLift

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset MvPolynomial OAI.Problem346.FiniteCharacter

noncomputable section

variable {n t d B : ℕ}

abbrev LeadingSlots (d : ℕ) {B : ℕ} (c : LeadingProfile B) :=
  ProfileSlots (leadingProfileCounts c) (leadingProfileWidths d B)

abbrev LeadingGroup (d : ℕ) {B : ℕ} (c : LeadingProfile B) :=
  profilePositionGroup (leadingProfileCounts c) (leadingProfileWidths d B)

abbrev LeadingWordSpace (t d B : ℕ) :=
  PiLp 2 (fun c : LeadingProfile B => WordEuclidean (LeadingSlots d c) t)

abbrev LeadingOperators (t d B : ℕ) :=
  Matrix (Fin t) (Fin t) ℂ ⊕ (∀ c : LeadingProfile B, LeadingGroup d c)

abbrev LeadingRowTarget (n t : ℕ) := MvPolynomial (Fin t) (RowPolynomial ℂ n t)

private def leadingPiAction (f : ∀ c : LeadingProfile B,
    WordEuclidean (LeadingSlots d c) t →ₗ[ℂ] WordEuclidean (LeadingSlots d c) t) :
    LeadingWordSpace t d B →ₗ[ℂ] LeadingWordSpace t d B where
  toFun v := WithLp.toLp 2 (fun c => f c (v c))
  map_add' v w := by
    apply PiLp.ext
    intro c
    exact map_add (f c) (v c) (w c)
  map_smul' r v := by
    apply PiLp.ext
    intro c
    exact map_smul (f c) r (v c)

private def leadingOperatorAt (a : LeadingOperators t d B) (c : LeadingProfile B) :
    WordEuclidean (LeadingSlots d c) t →ₗ[ℂ] WordEuclidean (LeadingSlots d c) t :=
  a.elim wordEuclideanAction (fun g => wordEuclideanPerm (g c).val)

def leadingOperator (a : LeadingOperators t d B) : LeadingWordSpace t d B →ₗ[ℂ] LeadingWordSpace t d B :=
  leadingPiAction (leadingOperatorAt a)

def leadingOperatorAdj (a : LeadingOperators t d B) : LeadingOperators t d B :=
  a.map Matrix.conjTranspose Inv.inv

def leadingTargetOperator (n : ℕ) (a : LeadingOperators t d B) :
    LeadingRowTarget n t →ₗ[ℂ] LeadingRowTarget n t :=
  a.elim (fun A => (splitColumnAction n A).toLinearMap) (fun _ => LinearMap.id)

def leadingWordEval (n t d B : ℕ) : LeadingWordSpace t d B →ₗ[ℂ] LeadingRowTarget n t where
  toFun v := ∑ c, leadingProfileWordEval n d B c (v c)
  map_add' v w := by
    change (∑ c, leadingProfileWordEval n d B c (v c + w c)) = _
    simp only [map_add, sum_add_distrib]
  map_smul' s v := by
    change (∑ c, leadingProfileWordEval n d B c (s • v c)) = s • ∑ c, leadingProfileWordEval n d B c (v c)
    simp only [map_smul, smul_sum]

theorem leadingWordEval_apply (v : LeadingWordSpace t d B) :
    leadingWordEval n t d B v = ∑ c, leadingProfileWordEval n d B c (v c) := rfl

theorem leadingOperator_inl_apply (A : Matrix (Fin t) (Fin t) ℂ) (v : LeadingWordSpace t d B)
    (c : LeadingProfile B) : leadingOperator (Sum.inl A) v c = wordEuclideanAction A (v c) := rfl

theorem leadingOperator_inr_apply (g : ∀ c : LeadingProfile B, LeadingGroup d c) (v : LeadingWordSpace t d B)
    (c : LeadingProfile B) : leadingOperator (Sum.inr g) v c = wordEuclideanPerm (g c).val (v c) := rfl

theorem leadingWordEval_equivariant (a : LeadingOperators t d B) (v : LeadingWordSpace t d B) :
    leadingWordEval n t d B (leadingOperator a v) =
      leadingTargetOperator n a (leadingWordEval n t d B v) := by
  cases a with
  | inl A =>
    simp only [leadingWordEval_apply, leadingTargetOperator, Sum.elim_inl, AlgHom.toLinearMap_apply,
      map_sum, leadingOperator_inl_apply, leadingProfileWordEval_matrix]
  | inr g =>
    simp only [leadingWordEval_apply, leadingTargetOperator, Sum.elim_inr, LinearMap.id_apply,
      leadingOperator_inr_apply, leadingProfileWordEval_perm]

theorem leadingOperator_inner_adjoint (a : LeadingOperators t d B) (u v : LeadingWordSpace t d B) :
    ⟪leadingOperator (leadingOperatorAdj a) u, v⟫_ℂ = ⟪u, leadingOperator a v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply sum_congr rfl
  intro c _
  cases a with
  | inl A =>
    change ⟪wordEuclideanAction A.conjTranspose (u c), v c⟫_ℂ = ⟪u c, wordEuclideanAction A (v c)⟫_ℂ
    rw [← wordEuclideanAction_adjoint, LinearMap.adjoint_inner_left]
  | inr g =>
    change ⟪wordEuclideanPerm (g c).val⁻¹ (u c), v c⟫_ℂ = ⟪u c, wordEuclideanPerm (g c).val (v c)⟫_ℂ
    rw [← wordEuclideanPerm_adjoint, LinearMap.adjoint_inner_left]

end
end Foulkes.FixedScale.Parts
