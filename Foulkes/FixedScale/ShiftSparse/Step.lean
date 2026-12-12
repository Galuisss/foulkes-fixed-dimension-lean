import Foulkes.FixedScale.ShiftSparse.Upper
import Foulkes.FixedScale.ShiftSparse.Pressure

namespace Foulkes.FixedScale.ShiftSparse

open Finset Real Foulkes.Finite Parts Spatial

noncomputable section

/-- Polynomial loss in the first shell bound and the exponentially
small normalization cost for admitting parts of size greater than `a`. -/
def shellLoss {r : ℕ} (x : Configuration r) (j : ℕ) (v : Fin (r+2) → ℝ) : ℝ :=
  log ((horizontalPredecessors (fun i ↦ x.rows i.succ) (j+1)).card *
    ((x.tailSize:ℝ)+1)*(r+2).factorial) +
    2*((x.tailSize:ℝ)+1)^(r+2)*exp ((x.a:ℝ)*v 0)

/-- Explicit cost of the count tilt, the rounding error, and the
polynomial prefactor in the local joint bound. -/
def layerCost {r d : ℕ} (x : Configuration r) (v : Fin (r+2) → ℝ) (ξ n C : ℝ) : ℝ :=
  4*ξ*(∑ i, width v i) + (2:ℝ)^(r+2)*tiltMixedConstant*ξ^(3/2:ℝ)*volume v +
    ξ*|mean (parts (r+2) d 2) (-ξ) v-n| + C*log x.a

theorem objective_shiftedLoads {k d : ℕ} (S : Finset (Atom k d)) (u : ℝ) (v : Fin k → ℝ)
    (ρ : Fin k → ℕ) :
    objective S u (shiftedLoads ρ) v =
      pressure S u v + (∑ i, (-v i)*((weightStaircase k i:ℝ)+1)) + ∑ i, (-v i)*ρ i := by
  unfold objective
  rw [add_assoc,← sum_add_distrib]
  apply congrArg (pressure S u v+·)
  apply sum_congr rfl
  intro i _
  unfold shiftedLoads youngShifted
  push_cast
  ring

theorem shell_at_point {r : ℕ} (x : Configuration r) (j : ℕ) (σ : Fin (r+2) → ℕ)
    (v : Fin (r+2) → ℝ) (hj : x.a ≤ j) (hm : j < x.second)
    (hσ : Horizontal (fun i ↦ x.rows i.succ) σ (j+1))
    (hmax : sourceShells x j ≤ ((horizontalPredecessors (fun i ↦ x.rows i.succ) (j+1)).card:ℝ) *
      shellCoefficient x.tailSize σ)
    (hv : ∀ i, v i < 0) (head : ∀ i, v i ≤ v 0) (ht : exp ((x.a:ℝ)*v 0) ≤ 1/2) :
    sourceShells x j ≤ exp (objective (parts (r+2) x.a 2) 0 (shiftedLoads σ) v + shellLoss x j v) := by
  rw [objective_shiftedLoads]
  let S := parts (r+2) x.a 2
  let p := pressure S 0 v + ∑ i, (-v i)*((weightStaircase (r+2) i:ℝ)+1)
  let A := horizontalPredecessors (fun i ↦ x.rows i.succ) (j+1)
  have hcard : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨σ,(mem_horizontalPredecessors _ _ _).mpr hσ⟩)
  have htab : x.a ≤ x.tailSize := by
    rw [Configuration.tailSize,Fin.sum_univ_succ]
    have := hj
    have hJ := hm
    change j < x.rows (0 : Fin (r+2)).succ at hJ
    have h₁ : x.a ≤ x.rows (0 : Fin (r+2)).succ := by
      by_contra! ha
      have hb := x.a_ge_two
      omega
    omega
  refine hmax.trans ((mul_le_mul_of_nonneg_left (shellCoefficient_le σ hv) hcard.le).trans ?_)
  have he := shell_pressure_le htab hv head ht
  have hc : 0 < (A.card:ℝ)*((x.tailSize:ℝ)+1)*(r+2).factorial :=
    mul_pos (mul_pos hcard (by positivity)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  unfold shellLoss
  change (A.card:ℝ)*(((x.tailSize:ℝ)+1)*(r+2).factorial*exp _) ≤
    exp (p+∑ i, (-v i)*σ i + (log ((A.card:ℝ)*((x.tailSize:ℝ)+1)*(r+2).factorial)+_))
  rw [← mul_assoc,← mul_assoc,← exp_log hc,← exp_add]
  apply exp_le_exp.mpr
  have hδ : (∑ i : Fin (r+2), v i) ≤ 0 := sum_nonpos fun i _ ↦ (hv i).le
  have hcalc (i : Fin (r+2)) : v i * (youngShifted σ i:ℝ) =
      -((-v i)*((weightStaircase (r+2) i:ℝ)+1)) - (-v i)*(σ i:ℝ) + (-v i) := by
    unfold youngShifted
    push_cast
    ring
  simp_rw [hcalc,sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  unfold p S
  rw [log_exp]
  linarith only [he,hδ]

theorem realized_row_step {r : ℕ} (x : Configuration r) (j n : ℕ) (σ : Fin (r+2) → ℕ)
    (i : Fin (r+2)) (v : Fin (r+2) → ℝ) (ξ C : ℝ)
    (hj : x.a ≤ j) (hm : j < x.second)
    (hσ : Horizontal (fun i ↦ x.rows i.succ) σ (j+1))
    (hmax : sourceShells x j ≤ ((horizontalPredecessors (fun i ↦ x.rows i.succ) (j+1)).card:ℝ) *
      shellCoefficient x.tailSize σ)
    (hn : n ≤ x.rows i.succ-σ i) (hcap : n ≤ j+1)
    (hroom : x.tailSize + x.second + (1+(r+2))*x.a ≤ n*x.a)
    (hreal : layer x n (rowLift σ i n) ≤ targetLayers x j)
    (hv : ∀ i, v i < 0) (head : ∀ i, v i ≤ v 0) (hξ : 0 ≤ ξ)
    (ht : exp ((x.a:ℝ)*v 0) ≤ 1/2)
    (hLower : exp (objective (parts (r+2) x.a 2) (-ξ) (shiftedLoads (rowLift σ i n)) v + ξ*n -
        C*log x.a) ≤ layer x n (rowLift σ i n))
    (hgain : layerCost (d:=x.a) x v ξ n C + shellLoss x j v ≤ n*(-v i)) : StepEstimate x j := by
  let ρ := rowLift σ i n
  let S := parts (r+2) x.a 2
  let p := pressure S 0 v + ∑ i, (-v i)*((weightStaircase (r+2) i:ℝ)+1)
  refine .absorb ⟨n,ρ,hcap,hroom,horizontal_rowLift hσ i hn,hreal,p,fun i ↦ -v i,σ,hσ,
    layerCost (d:=x.a) x v ξ n C,shellLoss x j v,?_,?_,?_⟩
  · refine (exp_le_exp.mpr ?_).trans hLower
    have he := untilted_objective_le (w:=shiftedLoads ρ) (nonsingleton (r+2) x.a) hv hξ (n:=n)
    rw [objective_shiftedLoads] at he
    unfold layerCost p S
    linarith only [he]
  · have h := shell_at_point x j σ v hj hm hσ hmax hv head ht
    rw [objective_shiftedLoads] at h
    exact h
  · have he (j : Fin (r+2)) : ((ρ j:ℕ):ℝ)-(σ j:ℝ) = if j=i then (n:ℝ) else 0 := by
      unfold ρ rowLift
      by_cases h : j=i <;> simp [h]
    simp_rw [he,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mul_comm (-v i)]
    exact hgain

end
end Foulkes.FixedScale.ShiftSparse
