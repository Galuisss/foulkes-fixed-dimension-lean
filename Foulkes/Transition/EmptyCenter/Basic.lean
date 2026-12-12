import Foulkes.Transition.CurveCentralTaylor
import Foulkes.Transition.MixedSpatialLoad
import Foulkes.FixedScale.Spatial.Center

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Spatial LargeBox
open scoped Classical
noncomputable section

variable {r d : ℕ}

def potential (z : ℂ) := -Complex.log (1-Complex.exp z)
def density (z : ℂ) := Complex.exp z/(1-Complex.exp z)
def centered (z h : ℂ) := potential (z+h) - potential z - density z*h

theorem centered_eq_linear (z : ℂ) (θ : ℝ) :
    centered z (Complex.I*(θ:ℂ)) = AtomLog.linear (Complex.exp z) θ 1 := by
  simp only [centered,potential,density,AtomLog.linear,AtomLog.value,AtomLog.arg,AtomLog.density,
    Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    Complex.exp_add]
  ring

def axisSum (d n : ℕ) (s : ℂ) (f : ℂ → ℂ) :=
  ∑ i ∈ range d, (f ((i:ℂ)+1)-f ((n:ℂ)+i+1-s))

def spatialLog (i : PositiveAlphabet r d) (p : Fin (r+2) → ℂ) : ℂ :=
  ∑ k, (i.val.2.val k:ℂ)*p k

def phase (φ : Fin (r+2) → ℝ) (i : Fin (r+2)) : ℂ := Complex.I*(φ i:ℂ)

def move (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (i : Fin (r+2)) : ℂ := p i+phase φ i

def endpointPressure (d n : ℕ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) : ℂ :=
  axisSum d n s (fun k => potential (p 0*k)) +
    ∑ i : PositiveAlphabet r d, potential (ξ+spatialLog i p)

def endpointCenter (d n : ℕ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) : ℂ :=
  axisSum d n s (fun k => centered (p 0*k) (phase φ 0*k)) +
    ∑ i : PositiveAlphabet r d, centered (ξ+spatialLog i p) (spatialLog i (phase φ))

def endpointSlope (d n : ℕ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) : ℂ :=
  axisSum d n s (fun k => density (p 0*k)*(phase φ 0*k)) +
    ∑ i : PositiveAlphabet r d, density (ξ+spatialLog i p)*spatialLog i (phase φ)

def mixedPressure (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) : ℂ :=
  (1-(t:ℂ))*endpointPressure q.a q.b s ξ p + (t:ℂ)*endpointPressure q.b q.a s ξ p

def mixedCenter (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ)
    (φ : Fin (r+2) → ℝ) : ℂ :=
  (1-(t:ℂ))*endpointCenter q.a q.b s ξ p φ + (t:ℂ)*endpointCenter q.b q.a s ξ p φ

def mixedSlope (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ)
    (φ : Fin (r+2) → ℝ) : ℂ :=
  (1-(t:ℂ))*endpointSlope q.a q.b s ξ p φ + (t:ℂ)*endpointSlope q.b q.a s ξ p φ

private theorem endpointPressure_eq (d n : ℕ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) :
    endpointPressure d n s ξ p =
      axisLogComplex (p 0) d n 0 s +
      complexPositiveCountPressure d (fun i => Complex.exp (p i)) (Complex.exp ξ) := by
  unfold endpointPressure axisSum axisLogComplex axisNumeratorAt
  congr 1
  · rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [potential,Complex.ofReal_zero,sub_zero,Nat.cast_zero,zero_add]
    ring
  · unfold complexPositiveCountPressure
    apply sum_congr rfl
    intro i _
    simp only [potential,spatialLog,positiveWeight,Complex.exp_add,Complex.exp_sum,
      Complex.exp_nat_mul]

theorem mixedPressure_eq (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) :
    mixedPressure q t s ξ p = complexMixedAxisPressure q (p 0) t 0 s +
      complexMixedColorPressure q t (fun i => Complex.exp (p i)) (Complex.exp ξ) := by
  simp only [mixedPressure,endpointPressure_eq,complexMixedAxisPressure,complexMixedColorPressure]
  ring

theorem mixedPressure_realCount (q : Configuration r) (t s : ℝ) (ξ : ℂ) (p : Fin (r+2) → ℂ) :
    mixedPressure q t s ξ p = complexMixedAxisPressure q (p 0) t s 0 +
      complexMixedColorPressure q t (fun i => Complex.exp (p i)) (Complex.exp ξ) := by
  rw [mixedPressure_eq]
  congr 1
  simp [complexMixedAxisPressure,axisLogComplex,axisNumeratorAt]

private theorem endpointCenter_eq (d n : ℕ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) :
    endpointCenter d n s ξ p φ =
      endpointPressure d n s ξ (move p φ) - endpointPressure d n s ξ p - endpointSlope d n s ξ p φ := by
  have hA (k : ℂ) : centered (p 0*k) (phase φ 0*k) =
      potential (move p φ 0*k) - potential (p 0*k) - density (p 0*k)*(phase φ 0*k) := by
    simp only [move,add_mul,centered]
  have hp (i : PositiveAlphabet r d) :
      spatialLog i (move p φ) = spatialLog i p + spatialLog i (phase φ) := by
    simp only [spatialLog,move,mul_add,sum_add_distrib]
  have hK (i : PositiveAlphabet r d) :
      centered (ξ+spatialLog i p) (spatialLog i (phase φ)) =
        potential (ξ+spatialLog i (move p φ)) - potential (ξ+spatialLog i p) -
          density (ξ+spatialLog i p)*spatialLog i (phase φ) := by
    simp only [centered,hp,add_assoc]
  simp only [endpointCenter,endpointPressure,endpointSlope,axisSum,hA,hK,sum_sub_distrib]
  ring

theorem mixedCenter_eq (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ)
    (φ : Fin (r+2) → ℝ) :
    mixedCenter q t s ξ p φ = mixedPressure q t s ξ (move p φ) -
      mixedPressure q t s ξ p - mixedSlope q t s ξ p φ := by
  simp only [mixedCenter,endpointCenter_eq,mixedPressure,mixedSlope]
  ring

@[simp] theorem spatialLog_base (i : PositiveAlphabet r d) (p : Fin (r+2) → ℝ) :
    spatialLog i (base p) = (positiveSpatialLog i p:ℂ) := by
  simp only [spatialLog,positiveSpatialLog_apply,base,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast]

@[simp] theorem spatialLog_phase (i : PositiveAlphabet r d) (φ : Fin (r+2) → ℝ) :
    spatialLog i (phase φ) = Complex.I*(positiveSpatialLog i φ:ℂ) := by
  simp only [spatialLog,positiveSpatialLog_apply,phase,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

@[simp] theorem density_ofReal (z : ℝ) : density (z:ℂ) = (binaryDensity z:ℂ) := by
  simp only [density,binaryDensity,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_one]

private theorem axisSlope_real (d n : ℕ) (s v θ : ℝ) :
    axisSum d n s (fun k => density ((v:ℂ)*k)*(Complex.I*(θ:ℂ)*k)) =
      Complex.I*((θ*axisSpatialLoad d n v s:ℝ):ℂ) := by
  unfold axisSum axisSpatialLoad
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_natCast]
  rw [show (n:ℂ)+i+1-s = ((n+i-s+1:ℝ):ℂ) by push_cast; ring]
  rw [show (i:ℂ)+1 = ((i+1:ℝ):ℂ) by simp]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,density_ofReal,density_ofReal]
  push_cast
  ring

private theorem positiveSlope_real (d : ℕ) (ξ : ℝ) (v φ : Fin (r+2) → ℝ) :
    (∑ i : PositiveAlphabet r d, density (ξ+spatialLog i (base v))*spatialLog i (phase φ)) =
      Complex.I*((∑ k, positiveSpatialLoad d v ξ k*φ k:ℝ):ℂ) := by
  simp only [spatialLog_base,spatialLog_phase,← Complex.ofReal_add,density_ofReal,positiveSpatialLoad,
    positiveSpatialLog_apply,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ)]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The logarithmic first variation on a real contour is the actual mixed spatial load. -/
theorem mixedSlope_real (q : Configuration r) (t s ξ : ℝ) (v φ : Fin (r+2) → ℝ) :
    mixedSlope q t s ξ (base v) φ =
      Complex.I*((∑ k, mixedSpatialLoad q t s ξ v k*φ k:ℝ):ℂ) := by
  simp only [mixedSlope,endpointSlope,base,phase,axisSlope_real,positiveSlope_real,mixedSpatialLoad]
  have hAxis :
      (∑ k : Fin (r+2), (if k=0 then (1-t)*axisSpatialLoad q.a q.b (v 0) s +
        t*axisSpatialLoad q.b q.a (v 0) s else 0)*φ k) =
        ((1-t)*axisSpatialLoad q.a q.b (v 0) s + t*axisSpatialLoad q.b q.a (v 0) s)*φ 0 := by
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  simp only [add_mul,sum_add_distrib,hAxis,mul_assoc,← mul_sum,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem mixedCenter_stationary (q : Configuration r) (t s ξ : ℝ) (v φ : Fin (r+2) → ℝ)
    (w : Fin (r+2) → ℝ) (hw : ∀ k, mixedSpatialLoad q t s ξ v k = w k) :
    mixedCenter q t s ξ (base v) φ =
      mixedPressure q t s ξ (move (base v) φ) - mixedPressure q t s ξ (base v) -
        Complex.I*((∑ k, w k*φ k:ℝ):ℂ) := by
  rw [mixedCenter_eq,mixedSlope_real]
  simp only [hw]

end
end Foulkes.FixedScale.Transition.EmptyCenter
