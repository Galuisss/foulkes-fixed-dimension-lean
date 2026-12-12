import Foulkes.FrameInterpolation.SpecializedRows
import Foulkes.FrameCommonRowsOpen
import Foulkes.FrameInterpolation.CoefficientTransport
import Mathlib.Algebra.MvPolynomial.Equiv

namespace Foulkes.FrameInterpolation

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K]
variable {Y Z : Type*}

/-- The auxiliary variables consist of the final independent coordinates,
the distinguished variable, and the common Vandermonde coordinates. -/
abbrev PackedAux (Y Z : Type*) := Z ⊕ Option Y

def packAux : MvPolynomial (PackedAux Y Z) K →+*
    MvPolynomial Z (Polynomial (MvPolynomial Y K)) :=
  (MvPolynomial.map (optionEquivLeft K Y).toRingHom).comp (sumAlgEquiv K Z (Option Y)).toRingHom

@[simp] theorem packAux_z (j : Z) :
    packAux (K:=K) (Y:=Y) (X (Sum.inl j)) = X j := by simp [packAux]
@[simp] theorem packAux_v :
    packAux (K:=K) (Y:=Y) (Z:=Z) (X (Sum.inr none)) = C Polynomial.X := by simp [packAux]
@[simp] theorem packAux_y (j : Y) :
    packAux (K:=K) (Z:=Z) (X (Sum.inr (some j))) = C (Polynomial.C (X j)) := by simp [packAux]
@[simp] theorem packAux_C (r : K) :
    packAux (Y:=Y) (Z:=Z) (C r) = C (Polynomial.C (C r)) := by simp [packAux]

theorem packAux_coeff (P : MvPolynomial (PackedAux Y Z) K) (dz : Z →₀ ℕ)
    (dv : ℕ) (dy : Y →₀ ℕ) :
    (((packAux P).coeff dz).coeff dv).coeff dy =
      P.coeff (dz.sumElim (dy.optionElim dv)) := by
  unfold packAux
  rw [RingHom.comp_apply, MvPolynomial.coeff_map]
  change (((optionEquivLeft K Y) ((sumAlgEquiv K Z (Option Y) P).coeff dz)).coeff dv).coeff dy = _
  rw [optionEquivLeft_coeff_coeff, coeff_sumAlgEquiv]

variable [Fintype Y] [Fintype Z]

theorem packAux_top_coeff (P : MvPolynomial (PackedAux Y Z) K) (e : ℕ) :
    (((packAux P).coeff (exponent fun _ : Z => e)).coeff e).coeff (exponent fun _ : Y => e) =
      P.coeff (exponent fun _ => e) := by
  rw [packAux_coeff]
  congr 1
  ext p
  cases p with
  | inl j => rfl
  | inr j => cases j <;> simp [Finsupp.optionElim_apply_eq_elim]

end
end Foulkes.FrameInterpolation
