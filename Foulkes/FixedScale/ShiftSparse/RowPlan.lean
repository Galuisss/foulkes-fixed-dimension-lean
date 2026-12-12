import Foulkes.FixedScale.ShiftSparse.PowerBounds
import Foulkes.FixedScale.ShiftSparse.Upper

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial

noncomputable section

structure RowPlan {r : ℕ} (x : Configuration r) (j : ℕ) where
  σ : Fin (r+2) → ℕ
  i : Fin (r+2)
  strip : Horizontal (fun i ↦ x.rows i.succ) σ (j+1)
  maximum : sourceShells x j ≤ ((horizontalPredecessors (fun i ↦ x.rows i.succ) (j+1)).card:ℝ) *
    shellCoefficient x.tailSize σ
  slack : min (x.rows (1:Fin (r+2)).succ/2) ((j+1)/(r+2)) ≤ x.rows i.succ-σ i
  gain : i=1 ∨ x.rows (1:Fin (r+2)).succ ≤ 2*σ 1

theorem rowPlan_exists {r : ℕ} (x : Configuration r) (j : ℕ) (hx : x.Legal)
    (hj : x.a ≤ j) (hm : j < x.second) : Nonempty (RowPlan x j) := by
  obtain ⟨σ,hσ,hm⟩ := exists_max_shell x hx j hj hm
  obtain ⟨i,hi,hi'⟩ := exists_gain_row hσ
  exact ⟨⟨σ,i,hσ,hm,hi,hi'⟩⟩

namespace RowPlan
variable {r : ℕ} {x : Configuration r} {j : ℕ} (p : RowPlan x j)

def upper : ℝ := min x.a ((x.rows p.i.succ-p.σ p.i : ℕ):ℝ)

theorem upper_nonneg : 0 ≤ p.upper := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem room_of_slack (hj : x.a ≤ j) {J : ℝ} (hJ : 1 ≤ J) (h : (x.a:ℝ) ≤ J*x.k)
    (ha : 4*(J+(r+2:ℝ)) ≤ x.a) : (x.a:ℝ)/(4*(J+(r+2:ℝ))) ≤ p.upper := by
  have hD : 0 < 4*(J+(r+2:ℝ)) := by linarith only [hJ,Nat.cast_nonneg (α:=ℝ) r]
  have hF : 1 ≤ 4*(J+(r+2:ℝ)) := by linarith only [hJ,Nat.cast_nonneg (α:=ℝ) r]
  refine le_min ((div_le_iff₀ hD).mpr (le_mul_of_one_le_right x.a_pos.le hF)) ?_
  have he : p.σ p.i ≤ x.rows p.i.succ := p.strip.below _
  let k := x.rows (1:Fin (r+2)).succ
  have hk : (k:ℝ) = x.k := rfl
  let v := x.rows p.i.succ-p.σ p.i
  have hv : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  have hK : (k:ℝ) < 2*((((k/2:ℕ):ℝ))+1) := by exact_mod_cast Nat.lt_mul_div_succ k (by decide : 0 < 2)
  have hJ' : ((j+1:ℕ):ℝ) < (r+2:ℝ)*((((j+1)/(r+2):ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (j+1) (by omega : 0 < r+2)
  apply (div_le_iff₀ hD).mpr
  change (x.a:ℝ) ≤ (v:ℝ)*(4*(J+(r+2:ℝ)))
  have hI : k/2 ≤ v ∨ (j+1)/(r+2) ≤ v := min_le_iff.mp p.slack
  rcases hI with hI|hI
  · have hI' : ((k/2:ℕ):ℝ) ≤ v := by exact_mod_cast hI
    have hmul₀ := mul_le_mul_of_nonneg_left hI' (show 0 ≤ 2*J by linarith only [hJ])
    have hmul₁ := mul_lt_mul_of_pos_left hK (zero_lt_one.trans_le hJ)
    have hmult := mul_nonneg hv (show 0 ≤ 2*J+4*(r+2:ℝ) by linarith only [hJ,Nat.cast_nonneg (α:=ℝ) r])
    rw [hk] at hmul₁
    nlinarith only [hmul₀,hmul₁,hmult,h,ha,Nat.cast_nonneg (α:=ℝ) r]
  · have hI' : ((((j+1)/(r+2)):ℕ):ℝ) ≤ v := by exact_mod_cast hI
    have hcast : (x.a:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast hj.trans (Nat.le_succ j)
    have hmul₀ := mul_le_mul_of_nonneg_left hI' (show 0 ≤ (r+2:ℝ) by positivity)
    have hmult := mul_nonneg hv (show 0 ≤ 4*J+3*(r+2:ℝ) by linarith only [hJ,Nat.cast_nonneg (α:=ℝ) r])
    nlinarith only [hJ',hcast,hmul₀,hmult,ha,hJ]

theorem lower (h : 2^(r+3) < x.k) {M t : ℝ} (ht : t ∈ Set.Icc 0 p.upper)
    (hs : 2*buffer r ≤ (x.a:ℝ)) (hu : x.m+(r+2:ℝ) < endpointConstant r M*(x.a:ℝ)^2) :
    Regular x.a (lift (shiftedLoads p.σ) p.i t) M := by
  have hc := ht.2.trans (min_le_right _ _)
  have hp (j) := shiftedLoads_real_lift_bounds p.strip p.i ht.1 hc j
  have hG := row_lift_geometry x p.strip p.i ht.1 hc
  exact ⟨hs,fun j ↦ (shiftedLoads_pos p.σ j).trans (hp j).1,
    shiftedLoads_real_lift_strict p.strip p.i ht.1 hc,h.trans_le hG.1,hG.2.1.trans_lt hu⟩

def Pick (M : ℝ) := RoundedCount (d:=x.a) p.σ p.i (countSpeed x.a) M 0 p.upper

theorem pick_exists {M : ℝ}
    (hr : ∀ t ∈ Set.Icc (0:ℝ) p.upper, Regular x.a (lift (shiftedLoads p.σ) p.i t) M)
    (hu : ∀ t ∈ Set.Icc (0:ℝ) p.upper, adaptiveTilt (shiftedLoads p.σ) p.i (countSpeed x.a) t ∈ Set.Icc (-M) (0:ℝ))
    (hm : (r+2:ℝ)*(1+Saddle.lowerConstant r M*2^(r+2)*lift (shiftedLoads p.σ) p.i p.upper 0/
      liftScale (shiftedLoads p.σ) p.i p.upper)*log (2*((x.a:ℝ)+1)) +
      2^(r+2)*Saddle.volumeConstant r M*liftScale (shiftedLoads p.σ) p.i p.upper*2 ≤ p.upper) :
    Nonempty (p.Pick M) := by
  have hs := liftScale_spec_of_nonneg (shiftedLoads_pos p.σ) p.i (show (0:ℝ) ≤ 0 from le_rfl)
  exact roundedCount_exists le_rfl p.upper_nonneg hr hu (mul_nonneg (Saddle.floorConstant_pos _ _).le hs.pos.le) hm

end RowPlan
end
end Foulkes.FixedScale.ShiftSparse
