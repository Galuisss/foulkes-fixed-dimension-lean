import Foulkes.Transition.Box.Loss

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
noncomputable section

variable {r d : ℕ}

def atomRadius (u : ℝ) (v : Fin (r+3) → ℝ) (α : Atom r d) :=
  exp (affineColorLog α u v)

namespace Rectangle
variable (B : Rectangle r d)

/-- Lower radius bounds in the long and short row coordinates. -/
structure Radii (u : ℝ) (v : Fin (r+3) → ℝ) (e : Fin (r+2) → ℝ) (T C κ : ℝ) : Prop where
  gauge : v 0 = 0
  count : -T ≤ u
  scale : 0 ≤ C
  anchor_pos : 0 < κ
  anchor_le : κ ≤ e B.anchor
  odds_pos : ∀ i, 0 < e i
  odds_le : ∀ i, e i ≤ 1
  long : ∀ i, 1 < B.width i → e i = 1
  spatial : ∀ i, log (e i)-C/(B.width i:ℝ) ≤ v i.succ

def baseExponent (C κ : ℝ) := (B.offset:ℝ)*log κ-C*((r+2:ℝ)*(1+B.offset))

def floorMass (T C κ : ℝ) := exp (-T+2*B.baseExponent C κ)

theorem floorMass_pos (T C κ : ℝ) : 0 < B.floorMass T C κ := exp_pos _

variable {u T C κ : ℝ} {v : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

theorem baseExponent_le (h : B.Radii u v e T C κ) : B.baseExponent C κ ≤ -C := by
  have hκ := log_nonpos h.anchor_pos.le (h.anchor_le.trans (h.odds_le _))
  have hprod : (1:ℝ) ≤ (r+2:ℝ)*(1+B.offset) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α:=ℝ) r])
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hc := mul_le_mul_of_nonneg_left hprod h.scale
  unfold baseExponent
  linarith only [hc,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) B.offset) hκ]

theorem coordinate_ratio (k : B.Grid) (i : Fin (r+2)) :
    (B.coordinates k i:ℝ)/B.width i ≤ 1+(B.offset:ℝ) := by
  have hw : (0:ℝ) < B.width i := Nat.cast_pos.mpr (B.width_pos i)
  have hW : (1:ℝ) ≤ B.width i := by exact_mod_cast Nat.succ_le_of_lt (B.width_pos i)
  have h₁ : ((k i).val:ℝ) ≤ B.width i := Nat.cast_le.mpr (k i).isLt.le
  have h₂ : (translation B.anchor B.offset i:ℝ) ≤ B.offset := by
    unfold translation
    split <;> simp
  rw [div_le_iff₀ hw,coordinates,Nat.cast_add]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α:=ℝ) B.offset)]

theorem base_spatial_lower (h : B.Radii u v e T C κ) (k : B.Grid) :
    B.baseExponent C κ ≤ ∑ i, (B.coordinates k i:ℝ)*v i.succ := by
  have hlog : ∑ i, (B.coordinates k i:ℝ)*log (e i) = (B.offset:ℝ)*log (e B.anchor) := by
    simp only [coordinates,Nat.cast_add,add_mul,sum_add_distrib]
    have hzero : ∑ i, ((k i).val:ℝ)*log (e i) = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hk : (k i).val = 0
      · simp [hk]
      have hm : 1 < B.width i := by
        have hki := (k i).isLt
        omega
      simp [h.long i hm]
    rw [hzero,zero_add]
    unfold translation
    simp only [Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  have hsize : ∑ i, ((B.coordinates k i:ℝ)/B.width i) ≤ (r+2:ℝ)*(1+B.offset) := by
    have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (r+2)))) => B.coordinate_ratio k i)
    simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using hh
  have hv := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h.spatial i) (Nat.cast_nonneg (α:=ℝ) (B.coordinates k i)))
  simp only [mul_sub,sum_sub_distrib] at hv
  have hsum : ∑ i, (B.coordinates k i:ℝ)*(C/B.width i) =
      C*∑ i, (B.coordinates k i:ℝ)/B.width i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hκ := log_le_log h.anchor_pos h.anchor_le
  have h₁ := mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg (α:=ℝ) B.offset)
  have h₂ := mul_le_mul_of_nonneg_left hsize h.scale
  rw [hlog,hsum] at hv
  unfold baseExponent
  linarith only [h₁,h₂,hv]

theorem shift_spatial_lower (h : B.Radii u v e T C κ) (i : Fin (r+2))
    (j : ℕ) (hj : j ≤ B.width i) :
    log (e i)-C ≤ (j:ℝ)*v i.succ := by
  have hW : (0:ℝ) < B.width i := Nat.cast_pos.mpr (B.width_pos i)
  have hlog : log (e i) ≤ (j:ℝ)*log (e i) := by
    by_cases hlong : 1 < B.width i
    · simp [h.long i hlong]
    have h₁ : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    exact (mul_le_mul_of_nonpos_right h₁ (log_nonpos (h.odds_pos i).le (h.odds_le i))).trans_eq'
      (one_mul _)
  have hC : (j:ℝ)*(C/(B.width i:ℝ)) ≤ C := by
    rw [← mul_div_assoc,div_le_iff₀ hW]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) h.scale).trans_eq (mul_comm _ _)
  have hh := mul_le_mul_of_nonneg_left (h.spatial i) (Nat.cast_nonneg (α:=ℝ) j)
  linarith only [hlog,hC,hh]

theorem radii_weights (h : B.Radii u v e T C κ) :
    B.Weights (atomRadius u v) e (B.floorMass T C κ) := by
  have hE := B.baseExponent_le h
  have hC := h.scale
  refine ⟨?_,?_,?_⟩
  · intro k
    rw [floorMass,atomRadius,exp_le_exp,affine_of_succ _ _ _ h.gauge]
    simp only [base_succ]
    linarith only [hE,hC,h.count,B.base_spatial_lower h k]
  · intro k
    rw [floorMass,atomRadius,exp_le_exp,B.affine_twice _ _ h.gauge,affine_of_succ _ _ _ h.gauge]
    simp only [base_succ]
    linarith only [h.count,B.base_spatial_lower h k]
  · intro i j hj k
    rw [floorMass,atomRadius,← exp_log (h.odds_pos i),← exp_add,exp_le_exp,
      B.affine_shifted _ _ h.gauge,affine_of_succ _ _ _ h.gauge]
    simp only [base_succ]
    linarith only [hE,h.count,B.base_spatial_lower h k,B.shift_spatial_lower h i j hj]

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
