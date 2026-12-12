import Foulkes.Transition.EmptyCenter.AtomBounds
import Foulkes.Transition.ActiveLocal.Factors
import Foulkes.Transition.CountPressure

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Spatial ActiveLocal ActiveShell
open Foulkes.Finite Foulkes.TailStability
open scoped Classical
noncomputable section

variable {r : ℕ}

def hasTail (β : Fin (r+2) → ℕ) : Prop := ∃ i : Fin (r+1), 0 < β i.succ

def tilt (ξ : ℂ) (β : Fin (r+2) → ℕ) : ℂ := if hasTail β then ξ else 0

def letterCenter (ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (β : Fin (r+2) → ℕ) : ℂ :=
  centered (tilt ξ β+∑ i, (β i:ℂ)*p i) (Complex.I*((∑ i,(β i:ℝ)*φ i:ℝ):ℂ))

def numeratorCenter (d n : ℕ) (s : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) : ℂ :=
  ∑ i ∈ range d, centered (p 0*((n:ℂ)+i+1-s)) (phase φ 0*((n:ℂ)+i+1-s))

theorem letterCenter_atom {d : ℕ} (ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ)
    (α : Atom (r+2) d) :
    letterCenter ξ p φ (part α) =
      centered (tilt ξ (part α)+occupation α p) (Complex.I*(phaseValue α φ:ℂ)) := by
  simp only [letterCenter,occupation,phaseValue,logAt,zero_add]

@[simp] theorem centered_zero_displacement (z : ℂ) : centered z 0 = 0 := by
  simp [centered]

@[simp] theorem letterCenter_zero (ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) :
    letterCenter ξ p φ 0 = 0 := by
  simp [letterCenter]

private theorem sum_single_occupation {K : Type} [Ring K] (i : Fin (r+2))
    (f : Fin (r+2) → K) : (∑ j, ((Pi.single i (1:ℕ) : Fin (r+2) → ℕ) j:K)*f j) = f i := by
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem letterCenter_single (ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (i : Fin (r+2)) :
    letterCenter ξ p φ (Pi.single i 1) =
      centered (tilt ξ (Pi.single i 1)+p i) (phase φ i) := by
  rw [letterCenter,sum_single_occupation i p,sum_single_occupation i φ]
  rfl

private theorem endpointCenter_eq_all (d n : ℕ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) :
    endpointCenter d n s ξ p φ =
      (∑ α : Atom (r+2) d, letterCenter ξ p φ (part α)) - numeratorCenter d n s p φ := by
  let f : (Fin (r+2) → ℕ) → ℂ := letterCenter ξ p φ
  let F (i : FirstRowAlphabet (r+2) d) := f i.2.val
  have hsum : (∑ α : Atom (r+2) d, f (part α)) = ∑ i, F i :=
    Fintype.sum_equiv (boundedTailEquiv r d) _ _ (fun _ => rfl)
  have hpos : (∑ i : PositiveAlphabet r d, F i.val) =
      ∑ i : PositiveAlphabet r d, centered (ξ+spatialLog i p) (spatialLog i (phase φ)) := by
    apply sum_congr rfl
    intro i _
    have ht : hasTail i.val.2.val := i.property
    rw [spatialLog_phase]
    simp only [F,f,letterCenter,tilt,ite_eq_left ht,spatialLog,positiveSpatialLog_apply]
  have haxis : (∑ i : {i : FirstRowAlphabet (r+2) d // ¬CountCurve.positiveColor i}, F i.val) =
      ∑ h ∈ range d, centered (p 0*((h:ℂ)+1)) (phase φ 0*((h:ℂ)+1)) := by
    rw [Fintype.sum_equiv (axisLetterEquiv r d) _
      (fun h => centered (p 0*(h.val:ℂ)) (phase φ 0*(h.val:ℂ)))]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Fin.val_succ,Nat.cast_zero,mul_zero,centered_zero_displacement,zero_add,
        Nat.cast_add,Nat.cast_one]
      exact Fin.sum_univ_eq_sum_range
        (fun h : ℕ => centered (p 0*((h:ℂ)+1)) (phase φ 0*((h:ℂ)+1))) d
    · intro i
      obtain ⟨h,rfl⟩ := (axisLetterEquiv r d).symm.surjective i
      rw [Equiv.apply_symm_apply]
      have hweight : (((axisLetterEquiv r d).symm h).val.2.val) =
          Fin.cons h.val (fun _ : Fin (r+1) => 0) := rfl
      have hi : ¬hasTail (Fin.cons h.val (fun _ : Fin (r+1) => 0)) := by simp [hasTail]
      simp only [F,f,letterCenter,tilt,hweight,ite_eq_right hi,zero_add,Fin.sum_univ_succ,Fin.cons_zero,
        Fin.cons_succ,Nat.cast_zero,zero_mul,sum_const_zero,add_zero,Complex.ofReal_mul,
        Complex.ofReal_natCast,phase]
      congr 1 <;> ring
  rw [show (∑ α : Atom (r+2) d, letterCenter ξ p φ (part α)) = ∑ i, F i from hsum,
    ← Fintype.sum_subtype_add_sum_subtype CountCurve.positiveColor F,hpos,haxis]
  unfold endpointCenter axisSum numeratorCenter
  rw [sum_sub_distrib]
  ring

/-- Each mixed endpoint consists of the common non-singleton spectrum,
singletons, the extra width shell, and the subtracted axis numerator. -/
theorem endpointCenter_split {a d : ℕ} (ha : 1 ≤ a) (had : a ≤ d)
    (n : ℕ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) :
    endpointCenter d n s ξ p φ =
      (∑ α ∈ parts (r+2) a 2, letterCenter ξ p φ (part α)) +
      (∑ i, letterCenter ξ p φ (Pi.single i 1)) +
      (∑ α ∈ added (r+2) a d, letterCenter ξ p φ (part α)) - numeratorCenter d n s p φ := by
  rw [endpointCenter_eq_all]
  have h := congrArg Multiplicative.toAdd (prod_split_atoms ha had
    (fun β => Multiplicative.ofAdd (letterCenter ξ p φ β)))
  simp only [toAdd_mul,toAdd_prod,toAdd_ofAdd,letterCenter_zero,add_zero] at h
  rw [h]

theorem referenceCenter_eq (x : Sample r) (hu : x.u = 0) (v : LargeBox.Phases r) :
    x.z.localLog false v =
      ∑ α ∈ parts (r+2) x.d 2, letterCenter 0 (base x.z.v) (x.phi false v) (part α) := by
  change Box.centeredLog (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) 0
    (Saddle.pad (x.phi false v)) = _
  simp only [← center_base,hu,complexCenter]
  apply sum_congr rfl
  intro α _
  have h : tilt (0:ℂ) (part α) = 0 := by simp [tilt]
  rw [letterCenter_atom,h,zero_add,occupation_base,centered_eq_linear,deformed_eq 0 x.z.v]
  simp only [increment,base,sub_self,mul_zero,sum_const_zero,add_zero,phaseValue]

end
end Foulkes.FixedScale.Transition.EmptyCenter
