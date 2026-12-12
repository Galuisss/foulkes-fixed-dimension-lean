import Foulkes.Parts.ExteriorOperators
import Foulkes.Parts.TranslationLaplacianAlgebra
import Mathlib.Algebra.Module.Torsion.Free

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset

noncomputable section

variable {t : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def translationDifferential (R : Fin t → Module.End ℂ V) : Module.End ℂ (ExteriorVectors t V) :=
  ∑ i, exteriorCreate i * exteriorCoeffAction (R i)

def translationCodifferential (L : Fin t → Module.End ℂ V) : Module.End ℂ (ExteriorVectors t V) :=
  ∑ i, exteriorContract i * exteriorCoeffAction (L i)

private theorem coeffAction_mul (L K : Module.End ℂ V) :
    exteriorCoeffAction (t := t) (L * K) = exteriorCoeffAction L * exteriorCoeffAction K := rfl

private theorem coeffAction_sub (L K : Module.End ℂ V) :
    exteriorCoeffAction (t := t) (L - K) = exteriorCoeffAction L - exteriorCoeffAction K := rfl

private theorem coeffAction_zero : exteriorCoeffAction (t := t) (0 : Module.End ℂ V) = 0 := rfl

private theorem coeffAction_compare (H : Module.End ℂ V) (i j : Fin t) :
    exteriorCoeffAction (t := t) (if i = j then H else 0) =
      if i = j then exteriorCoeffAction H else 0 := by
  split_ifs <;> simp only [coeffAction_zero]

private theorem coeffAction_create_commutes (i : Fin t) (L : Module.End ℂ V) :
    Commute (exteriorCoeffAction L) (exteriorCreate i) := by
  ext v
  exact congrArg (fun w : ExteriorVectors t V => w _) (exteriorCreate_coeff_commute i L v).symm

private theorem coeffAction_contract_commutes (i : Fin t) (L : Module.End ℂ V) :
    Commute (exteriorCoeffAction L) (exteriorContract i) := by
  ext v
  exact congrArg (fun w : ExteriorVectors t V => w _) (exteriorContract_coeff_commute i L v).symm

theorem translationDifferential_sq_zero (R : Fin t → Module.End ℂ V)
    (hComm : ∀ i j, Commute (R i) (R j)) :
    translationDifferential R * translationDifferential R = 0 := by
  let _ := HasUniqueDiv.of_isTorsionFree ℂ (Module.End ℂ (ExteriorVectors t V))
  unfold translationDifferential
  have hShift (i j : Fin t) :
      (exteriorCreate i * exteriorCoeffAction (R i)) * (exteriorCreate j * exteriorCoeffAction (R j)) =
        (exteriorCreate i * exteriorCreate j) * exteriorCoeffAction (R i * R j) := by
    rw [coeffAction_mul]
    calc
      _ = exteriorCreate i * ((exteriorCoeffAction (R i) * exteriorCreate j) * exteriorCoeffAction (R j)) := by
        simp only [mul_assoc]
      _ = _ := by rw [(coeffAction_create_commutes j (R i)).eq]; simp only [mul_assoc]
  apply sum_anticommuting_square_zero
  · intro i
    rw [hShift]
    ext v
    exact congrArg (fun w : ExteriorVectors t V => w _) (exteriorCreate_same i (exteriorCoeffAction (R i * R i) v))
  · intro i j hij
    rw [hShift, hShift, (hComm j i).eq]
    ext v
    exact congrArg (fun w : ExteriorVectors t V => w _)
      (exteriorCreate_anticommute hij (exteriorCoeffAction (R i * R j) v))

theorem translationDifferential_adjoint [FiniteDimensional ℂ V] (R L : Fin t → Module.End ℂ V)
    (hAdj : ∀ i, (R i).adjoint = L i) :
    (translationDifferential R).adjoint = translationCodifferential L := by
  unfold translationDifferential translationCodifferential
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change ((exteriorCreate i).comp (exteriorCoeffAction (R i))).adjoint = _
  rw [LinearMap.adjoint_comp, exteriorCoeffAction_adjoint, exteriorCreate_adjoint, hAdj]
  exact (coeffAction_contract_commutes i (L i)).eq

/-- The commutator form of the translation Laplacian for matrix-unit actions. -/
theorem translation_laplacian_eq (R L : Fin t → Module.End ℂ V) (H : Module.End ℂ V)
    (E : Fin t → Fin t → Module.End ℂ V)
    (hLie : ∀ i j, R i * L j - L j * R i = (if i = j then H else 0) - E j i) :
    translationCodifferential L * translationDifferential R +
      translationDifferential R * translationCodifferential L =
        (∑ i, exteriorCoeffAction (L i * R i)) +
        (∑ i, exteriorCreate i * exteriorContract i * exteriorCoeffAction H) -
        ∑ i, ∑ j, exteriorCreate i * exteriorContract j * exteriorCoeffAction (E j i) := by
  have hCAR (i j : Fin t) :
      exteriorContract (V := V) j * exteriorCreate i + exteriorCreate i * exteriorContract j =
        if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      ext v
      exact congrArg (fun w : ExteriorVectors t V => w _) (exteriorContract_create_same i v)
    · rw [ite_eq_right hij]
      ext v
      have he := exteriorContract_create_anticommute (Ne.symm hij) v
      have hz : exteriorContract j (exteriorCreate i v) + exteriorCreate i (exteriorContract j v) = 0 := by
        rw [he, neg_add_cancel]
      exact congrArg (fun w : ExteriorVectors t V => w _) hz
  have hComm (i j : Fin t) :
      exteriorCoeffAction (t := t) (R i) * exteriorCoeffAction (L j) -
          exteriorCoeffAction (L j) * exteriorCoeffAction (R i) =
        (if i = j then exteriorCoeffAction H else 0) - exteriorCoeffAction (E j i) := by
    rw [← coeffAction_mul, ← coeffAction_mul, ← coeffAction_sub, hLie, coeffAction_sub,
      coeffAction_compare]
  unfold translationCodifferential translationDifferential
  rw [translation_laplacian_expansion exteriorCreate exteriorContract
    (fun j => exteriorCoeffAction (L j)) (fun i => exteriorCoeffAction (R i))
    (fun i j => coeffAction_create_commutes j (L i)) (fun i j => coeffAction_contract_commutes j (R i)) hCAR]
  simp only [hComm]
  simp only [← coeffAction_mul, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    ite_true, add_sub_assoc]

end
end Foulkes.FixedScale.Parts
