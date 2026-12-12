import Foulkes.FixedScale.ShiftSparse.Gain
import Foulkes.FixedScale.Spatial.RoundedMean

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial

noncomputable section

def adaptiveTilt {r : ℕ} (w : Fin (r+2) → ℝ) (i : Fin (r+2)) (L t : ℝ) : ℝ :=
  -L * liftScale w i t / (lift w i (max 0 t) 0)

theorem continuous_adaptiveTilt {r : ℕ} {w : Fin (r+2) → ℝ} (hw : ∀ i, 1 ≤ w i)
    (i : Fin (r+2)) (L : ℝ) : Continuous (adaptiveTilt w i L) := by
  have hp : Continuous (fun t : ℝ ↦ lift w i (max 0 t) 0) := by
    unfold lift
    split_ifs <;> fun_prop
  refine (continuous_const.mul (continuous_liftScale hw i)).div hp fun t ↦ ?_
  have ht : 1 ≤ lift w i (max 0 t) 0 := by
    unfold lift
    split_ifs
    · exact (hw 0).trans (le_add_of_nonneg_right (le_max_left _ _))
    · simpa using hw 0
  exact (zero_lt_one.trans_le ht).ne'

theorem adaptiveTilt_eq {r : ℕ} {w : Fin (r+2) → ℝ}
    (i : Fin (r+2)) (L : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    adaptiveTilt w i L t = -L/(lift w i t 0/liftScale w i t) := by
  unfold adaptiveTilt
  rw [max_eq_right ht,div_div_eq_mul_div]

/-- A joint contour selected at a real crossing and then moved to the
integer spatial load while keeping the same count tilt. -/
structure RoundedCount {r d : ℕ} (σ : Fin (r+2) → ℕ) (i : Fin (r+2)) (L M l m : ℝ) where
  t : ℝ
  inside : t ∈ Set.Icc l m
  nonneg : 0 ≤ t
  y : Saddle d (lift (shiftedLoads σ) i t) (adaptiveTilt (shiftedLoads σ) i L t)
  mean : y.countMean = t
  tilt : adaptiveTilt (shiftedLoads σ) i L t ∈ Set.Icc (-M) (0:ℝ)
  regular : Regular d (shiftedLoads (rowLift σ i ⌊t⌋₊)) M
  z : Saddle d (shiftedLoads (rowLift σ i ⌊t⌋₊)) (adaptiveTilt (shiftedLoads σ) i L t)

variable {r d : ℕ} {μ σ : Fin (r+2) → ℕ} {k : ℕ} {i : Fin (r+2)} {L M l m : ℝ}

/-- Both endpoint mean estimates and the spatial regularity suffice for
selection of an integer-layer contour. -/
theorem roundedCount_exists (hl : 0 ≤ l) (hlm : l ≤ m)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) m, Regular d (lift (shiftedLoads σ) i t) M)
    (hu : ∀ t ∈ Set.Icc l m, adaptiveTilt (shiftedLoads σ) i L t ∈ Set.Icc (-M) (0:ℝ))
    (hl₀ : l ≤ Saddle.floorConstant r M*liftScale (shiftedLoads σ) i l)
    (hm : (r+2:ℝ)*(1+Saddle.lowerConstant r M*2^(r+2)*lift (shiftedLoads σ) i m 0/
      liftScale (shiftedLoads σ) i m)*log (2*((d:ℝ)+1)) +
      2^(r+2)*Saddle.volumeConstant r M*liftScale (shiftedLoads σ) i m*2 ≤ m) :
    Nonempty (RoundedCount (d:=d) σ i L M l m) := by
  have hs₀ := liftScale_spec_of_nonneg (shiftedLoads_pos σ) i hl
  have hs₁ := liftScale_spec_of_nonneg (shiftedLoads_pos σ) i (hl.trans hlm)
  obtain ⟨t,ht,y,hmean⟩ := lift_to_adaptive_count i hlm _
    (continuous_adaptiveTilt (shiftedLoads_pos σ) i L).continuousOn hu
    (fun t ht ↦ hr t ⟨hl.trans ht.1,ht.2⟩) hs₀ hs₁ hl₀ hm
  have hnonneg := hl.trans ht.1
  have hround : Regular d (shiftedLoads (rowLift σ i ⌊t⌋₊)) M := by
    rw [shiftedLoads_lift]
    exact hr _ ⟨Nat.cast_nonneg _,(Nat.floor_le hnonneg).trans ht.2⟩
  refine ⟨⟨t,ht,hnonneg,y,hmean,hu t ht,hround,hround.solve (hu t ht)⟩⟩

namespace RoundedCount
variable (p : RoundedCount (d:=d) σ i L M l m)

def n : ℕ := ⌊p.t⌋₊
def rho : Fin (r+2) → ℕ := rowLift σ i p.n
def u : ℝ := adaptiveTilt (shiftedLoads σ) i L p.t
def scale : ℝ := liftScale (shiftedLoads σ) i p.n
def realScale : ℝ := liftScale (shiftedLoads σ) i p.t

theorem cap (h : m ≤ (μ i-σ i : ℕ)) : p.n ≤ μ i-σ i :=
  Nat.cast_le.mp ((Nat.floor_le p.nonneg).trans (p.inside.2.trans h))

theorem rounded_diff : 0 ≤ p.t-p.n ∧ p.t-p.n < 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le p.nonneg),sub_lt_iff_lt_add.mpr (by
    simpa only [n,add_comm (1:ℝ)] using Nat.lt_floor_add_one p.t)⟩

theorem rounded_loads (j : Fin (r+2)) : shiftedLoads p.rho j ≤ lift (shiftedLoads σ) i p.t j ∧
    lift (shiftedLoads σ) i p.t j ≤ shiftedLoads p.rho j+1 := by
  have he : shiftedLoads p.rho = lift (shiftedLoads σ) i p.n := shiftedLoads_lift σ i p.n
  rw [he]
  unfold lift
  have hd := p.rounded_diff
  split_ifs <;> constructor <;> linarith only [hd.1,hd.2]

theorem scale_spec : Scale (shiftedLoads p.rho) p.scale := by
  rw [rho,shiftedLoads_lift]
  exact liftScale_spec_of_nonneg (shiftedLoads_pos σ) i (Nat.cast_nonneg _)

theorem realScale_spec : Scale (lift (shiftedLoads σ) i p.t) p.realScale :=
  liftScale_spec_of_nonneg (shiftedLoads_pos σ) i p.nonneg

theorem scale_comparison : p.scale ≤ p.realScale ∧ p.realScale ≤ 2*p.scale :=
  ⟨p.scale_spec.below p.realScale_spec (fun j ↦ (p.rounded_loads j).1)
      (fun j ↦ (zero_le_one.trans (shiftedLoads_pos _ j)).trans (p.rounded_loads j).1),
    p.realScale_spec.rel_le p.scale_spec (by norm_num) (fun j ↦ zero_le_one.trans (shiftedLoads_pos _ j))
      (fun j ↦ (p.rounded_loads j).2.trans (by linarith only [shiftedLoads_pos p.rho j]))⟩

theorem count_lower : Saddle.floorConstant r M * p.scale ≤ (p.n:ℝ)+1 := by
  have hw : 2^(r+3) < lift (shiftedLoads σ) i p.t 0 := p.regular.lower.trans_le (p.rounded_loads 0).1
  have ht := p.y.count_lower hw p.tilt.1 p.realScale_spec
  rw [p.mean] at ht
  exact (mul_le_mul_of_nonneg_left p.scale_comparison.1 (Saddle.floorConstant_pos _ _).le).trans
    (ht.trans (Nat.lt_floor_add_one _).le)

end RoundedCount
end
end Foulkes.FixedScale.ShiftSparse
