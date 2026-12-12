import Foulkes.FixedScale.Spatial.PhaseLimit
import Foulkes.FixedScale.LargeBox.Cube

namespace Foulkes.FixedScale.Spatial

open Finset Real MeasureTheory
open LargeBox (Phases cube)
noncomputable section

variable {r : ℕ}

/-- The count layer is alternating in every spatial letter.
The shift term is alternating only in the tail letters. -/
def inversionWeyl {R : Type*} [CommRing R] (joint : Bool) (y : Fin (r+2) → R) : R :=
  ∏ i, ∏ j ∈ Ioi i, if joint = true ∨ i ≠ 0 then y i-y j else 1

def inversionSingletons {R : Type*} [CommRing R] (joint : Bool) (y : Fin (r+2) → R) : R :=
  if joint then ∏ i, (1-y i) else 1

namespace Sample

variable (x : Sample r)

def inversionRadius (i : Fin (r+2)) : ℝ := exp (x.z.v i)

def inversionPoint (φ : Fin (r+2) → ℝ) (i : Fin (r+2)) : ℂ :=
  (x.inversionRadius i:ℂ)*Complex.exp (Complex.I*(φ i:ℂ))

def inversionLeading (joint : Bool) : ℝ :=
  inversionWeyl joint x.inversionRadius*inversionSingletons joint x.inversionRadius

def inversionWeylRatio (joint : Bool) (φ : Fin (r+2) → ℝ) : ℂ :=
  inversionWeyl joint (x.inversionPoint φ)/((inversionWeyl joint x.inversionRadius:ℝ):ℂ)

def inversionSingletonRatio (joint : Bool) (φ : Fin (r+2) → ℝ) : ℂ :=
  inversionSingletons joint (x.inversionPoint φ)/((inversionSingletons joint x.inversionRadius:ℝ):ℂ)

/-- The frequency correction for the one-unit offset of the spatial loads
and for the prescribed count. -/
def inversionPhase (joint : Bool) (V : Phases r) : ℝ :=
  (if joint then x.z.countMean-(x.n:ℝ) else 0)*x.psi joint V + ∑ i, x.phi joint V i

def inversionIntegrand (joint : Bool) (V : Phases r) : ℂ :=
  Complex.exp (x.z.localLog joint V) * x.inversionWeylRatio joint (x.phi joint V) *
    x.inversionSingletonRatio joint (x.phi joint V) *
    Complex.exp (Complex.I*(x.inversionPhase joint V:ℂ))

def inversionDomain (joint : Bool) : Set (Phases r) :=
  {V | x.psi joint V ∈ Set.Ioc (-π) π ∧ x.phi joint V ∈ cube (r+2)}

def inversionKernel (joint : Bool) : Phases r → ℂ :=
  (x.inversionDomain joint).indicator fun V =>
    x.inversionIntegrand joint V * (if joint then 1 else (exp (-(V 0)^2):ℂ))

def inversionLogRadius (joint : Bool) : ℝ :=
  (if joint then (x.n:ℝ)*x.u else 0)+∑ i, (x.L i:ℝ)*x.z.v i

def inversionPressure : ℝ := pressure (parts (r+2) x.d 2) x.u x.z.v

def inversionNormalization (joint : Bool) : ℝ :=
  if joint then (2*π)^(r+3) else (2*π)^(r+2)*√π

def inversionPrefactor (joint : Bool) : ℝ :=
  exp (x.inversionPressure-x.inversionLogRadius joint) * x.inversionLeading joint *
    (x.z.scale joint).det / inversionNormalization (r:=r) joint

theorem inversionWeyl_pos (joint : Bool) : 0 < inversionWeyl joint x.inversionRadius := by
  apply prod_pos
  intro i _
  apply prod_pos
  intro j hj
  split_ifs
  · exact sub_pos.mpr (exp_lt_exp.mpr (x.z.strict (mem_Ioi.mp hj)))
  · exact zero_lt_one

theorem inversionSingletons_pos (joint : Bool) : 0 < inversionSingletons joint x.inversionRadius := by
  cases joint
  · exact zero_lt_one
  change 0 < ∏ i, (1-exp (x.z.v i))
  exact prod_pos fun i _ => sub_pos.mpr (exp_lt_one_iff.mpr (x.z.neg i))

theorem inversionLeading_pos (joint : Bool) : 0 < x.inversionLeading joint :=
  mul_pos (x.inversionWeyl_pos joint) (x.inversionSingletons_pos joint)

theorem inversionNormalization_pos (joint : Bool) : 0 < inversionNormalization (r:=r) joint := by
  have hπ := pi_pos
  cases joint <;> unfold inversionNormalization <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    <;> positivity

theorem inversionPrefactor_pos (joint : Bool) : 0 < x.inversionPrefactor joint :=
  div_pos (mul_pos (mul_pos (exp_pos _) (x.inversionLeading_pos joint)) (x.z.scale_pos joint))
    (inversionNormalization_pos joint)

end Sample
end
end Foulkes.FixedScale.Spatial
