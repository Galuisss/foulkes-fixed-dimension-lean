import Foulkes.Parts.TranslationDifferential

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {t : ℕ}

private theorem create_anticommute_add (i j : Fin t) :
    (exteriorCreate (V := V) i) * exteriorCreate j + exteriorCreate j * exteriorCreate i = 0 := by
  ext v
  rename_i s
  by_cases h : i = j
  · subst j
    have he : exteriorCreate i (exteriorCreate i v) + exteriorCreate i (exteriorCreate i v) = 0 := by
      rw [exteriorCreate_same, add_zero]
    exact congrArg (fun w : ExteriorVectors t V => w s) he
  · have he : exteriorCreate i (exteriorCreate j v) + exteriorCreate j (exteriorCreate i v) = 0 := by
      rw [exteriorCreate_anticommute h, neg_add_cancel]
    exact congrArg (fun w : ExteriorVectors t V => w s) he

private theorem contract_create_anticommute_add (i j : Fin t) :
    (exteriorContract (V := V) j) * exteriorCreate i + exteriorCreate i * exteriorContract j =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    ext v
    exact congrArg (fun w : ExteriorVectors t V => w _) (exteriorContract_create_same i v)
  · rw [ite_eq_right h]
    ext v
    have he : exteriorContract j (exteriorCreate i v) + exteriorCreate i (exteriorContract j v) = 0 := by
      rw [exteriorContract_create_anticommute (Ne.symm h), neg_add_cancel]
    exact congrArg (fun w : ExteriorVectors t V => w _) he

private theorem exteriorColor_create_commutator (i j k : Fin t) :
    (exteriorCreate (V := V) i * exteriorContract j) * exteriorCreate k -
      exteriorCreate k * (exteriorCreate i * exteriorContract j) =
      if k = j then exteriorCreate i else 0 := by
  calc
    _ = exteriorCreate i * (exteriorContract j * exteriorCreate k + exteriorCreate k * exteriorContract j) -
        (exteriorCreate i * exteriorCreate k + exteriorCreate k * exteriorCreate i) * exteriorContract j := by
      noncomm_ring
    _ = _ := by
      rw [contract_create_anticommute_add, create_anticommute_add, zero_mul, sub_zero, mul_ite, mul_one, mul_zero]

/-- Tail matrix units act on both the coefficient module and its exterior factors. -/
def totalTailOperator (E : Fin t → Fin t → Module.End ℂ V) (i j : Fin t) :
    Module.End ℂ (ExteriorVectors t V) :=
  exteriorCoeffAction (E i j) + exteriorCreate i * exteriorContract j

private theorem translation_commutator_step {A : Type*} [Ring A] (P C B X Y : A)
    (hPX : Commute P X) (hYC : Commute Y C) (hYB : Commute Y B) :
    (P + C * B) * (X * Y) - (X * Y) * (P + C * B) =
      X * (P * Y - Y * P) + ((C * B) * X - X * (C * B)) * Y := by
  have h₁ : P * (X * Y) = X * (P * Y) := by rw [← mul_assoc, hPX.eq, mul_assoc]
  have h₂ : (X * Y) * (C * B) = (X * (C * B)) * Y := by
    have h := (hYC.mul_right hYB).eq
    rw [mul_assoc, h, ← mul_assoc]
  rw [add_mul, mul_add, h₁, h₂]
  noncomm_ring

/-- The translation differential is equivariant for the total tail action. -/
theorem totalTailOperator_commute_differential (R : Fin t → Module.End ℂ V)
    (E : Fin t → Fin t → Module.End ℂ V)
    (hLie : ∀ i j k, E i j * R k - R k * E i j = -(if i = k then R j else 0))
    (i j : Fin t) : Commute (totalTailOperator E i j) (translationDifferential R) := by
  apply sub_eq_zero.mp
  unfold totalTailOperator translationDifferential
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  let P := exteriorCoeffAction (t := t) (E i j)
  have hp (k : Fin t) : Commute P (exteriorCreate k) := LinearMap.ext (fun v =>
    (exteriorCreate_coeff_commute k (E i j) v).symm)
  have hc (k : Fin t) : Commute (exteriorCoeffAction (R k)) (exteriorCreate i) :=
    LinearMap.ext (fun v => (exteriorCreate_coeff_commute i (R k) v).symm)
  have hb (k : Fin t) : Commute (exteriorCoeffAction (R k)) (exteriorContract j) :=
    LinearMap.ext (fun v => (exteriorContract_coeff_commute j (R k) v).symm)
  have hStep (k : Fin t) :
      (P + exteriorCreate i * exteriorContract j) * (exteriorCreate k * exteriorCoeffAction (R k)) -
        (exteriorCreate k * exteriorCoeffAction (R k)) * (P + exteriorCreate i * exteriorContract j) =
          -(if i = k then exteriorCreate k * exteriorCoeffAction (R j) else 0) +
            (if k = j then exteriorCreate i * exteriorCoeffAction (R k) else 0) := by
    rw [translation_commutator_step _ _ _ _ _ (hp k) (hc k) (hb k), exteriorColor_create_commutator]
    have he : P * exteriorCoeffAction (R k) - exteriorCoeffAction (R k) * P =
        -(if i = k then exteriorCoeffAction (R j) else 0) := by
      have hh := congrArg (exteriorCoeffAction (t := t)) (hLie i j k)
      by_cases h : i = k
      · rw [ite_eq_left h] at hh ⊢
        exact hh
      · rw [ite_eq_right h] at hh ⊢
        exact hh
    rw [he, mul_neg, mul_ite, ite_mul, mul_zero, zero_mul]
  change (∑ k,
    ((P + exteriorCreate i * exteriorContract j) * (exteriorCreate k * exteriorCoeffAction (R k)) -
      (exteriorCreate k * exteriorCoeffAction (R k)) * (P + exteriorCreate i * exteriorContract j))) = 0
  simp only [hStep, sum_add_distrib, sum_neg_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, neg_add_cancel]

theorem totalTailOperator_adjoint [FiniteDimensional ℂ V] (E : Fin t → Fin t → Module.End ℂ V)
    (hAdj : ∀ i j, (E i j).adjoint = E j i) (i j : Fin t) :
    (totalTailOperator E i j).adjoint = totalTailOperator E j i := by
  have hC : (exteriorContract (V := V) j).adjoint = exteriorCreate j := by
    rw [← exteriorCreate_adjoint j, LinearMap.adjoint_adjoint]
  have hExt : ((exteriorCreate (V := V) i) * exteriorContract j).adjoint =
      exteriorCreate j * exteriorContract i := by
    change ((exteriorCreate (V := V) i).comp (exteriorContract j)).adjoint =
      (exteriorCreate j).comp (exteriorContract i)
    rw [LinearMap.adjoint_comp, exteriorCreate_adjoint, hC]
  unfold totalTailOperator
  rw [map_add, exteriorCoeffAction_adjoint, hAdj, hExt]

theorem totalTailOperator_commute_codifferential [FiniteDimensional ℂ V]
    (R L : Fin t → Module.End ℂ V) (E : Fin t → Fin t → Module.End ℂ V)
    (hLie : ∀ i j k, E i j * R k - R k * E i j = -(if i = k then R j else 0))
    (hRL : ∀ i, (R i).adjoint = L i) (hAdj : ∀ i j, (E i j).adjoint = E j i) (i j : Fin t) :
    Commute (totalTailOperator E i j) (translationCodifferential L) := by
  have h := congrArg (fun X : Module.End ℂ (ExteriorVectors t V) => X.adjoint)
    (totalTailOperator_commute_differential R E hLie j i).eq
  change ((totalTailOperator E j i).comp (translationDifferential R)).adjoint =
    ((translationDifferential R).comp (totalTailOperator E j i)).adjoint at h
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, translationDifferential_adjoint R L hRL,
    totalTailOperator_adjoint E hAdj] at h
  exact h.symm

end
end Foulkes.FixedScale.Parts
