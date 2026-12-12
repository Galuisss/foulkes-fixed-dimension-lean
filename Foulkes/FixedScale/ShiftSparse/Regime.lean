import Foulkes.FixedScale.ShiftSparse.Pay

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial

noncomputable section

/-- Algebraic realization of the unrestricted layer within the target
translation sector, with sufficient room for every chosen part. -/
def LayerRealizationInput (r : ℕ) : Prop :=
  ∀ (x : Configuration r) (j n : ℕ) (ρ : Fin (r+2) → ℕ),
    1 ≤ n → n ≤ j+1 → 2*x.tailSize ≤ (n-1-(r+2))*x.a →
    Horizontal (fun i ↦ x.rows i.succ) ρ (j+1-n) → layer x n ρ ≤ targetLayers x j

private theorem picked_step_eventually {r : ℕ} (hLocal : LocalCountInput r) (hReal : LayerRealizationInput r)
    (x : ℕ → Configuration r) (j : ℕ → ℕ) (p : ∀ n, RowPlan (x n) (j n)) (q : ∀ n, (p n).Pick 1)
    (ha : Tendsto (fun n ↦ (x n).a) atTop atTop) (hx : ∀ᶠ n in atTop, (x n).Legal)
    (hR : Tendsto (fun n ↦ (x n).scale/((x n).a:ℝ)) atTop (𝓝 0))
    (hj : ∀ᶠ n in atTop, (x n).a ≤ j n ∧ j n < min (x n).b (x n).second)
    (hRows : ∃ J D : ℝ, 1 ≤ J ∧ 1 ≤ D ∧
      ∀ᶠ n in atTop, ((x n).a:ℝ) ≤ J*(x n).k ∧ (x n).m+(r+2:ℝ) ≤ D*(x n).k) :
    ∀ᶠ n in atTop, StepEstimate (x n) (j n) := by
  unfold RowPlan.Pick at q
  obtain ⟨hr,hCW,hwidth,hcap⟩ := picked_window p q ha hR hRows
  obtain ⟨C,hL⟩ := hLocal x (fun n ↦ (q n).rho) (fun n ↦ (q n).sample) 1
    (Eventually.of_forall fun _ ↦ ⟨rfl,rfl⟩) ha hr hCW hwidth hcap
  obtain ⟨g,hg,hRoom⟩ := picked_gain_room p q ha hR hRows
  have hPay := picked_losses_paid p q ha hR hx hRows C g hg
  filter_upwards [hj,hRoom,hPay,hL] with t ht hroom hpay hL'
  let y := q t
  let z := p t
  change 2*(x t).tailSize+(1+(r+2))*(x t).a ≤ y.n*(x t).a ∧ _ at hroom
  have hcap' : y.n ≤ j t+1 := (z.pick_le y).trans (ht.1.trans (Nat.le_succ _))
  have ha' : 0 < (x t).a := by have := (x t).a_ge_two; omega
  have hn' : 1+(r+2) ≤ y.n := by
    apply Nat.le_of_mul_le_mul_right _ ha'
    exact (Nat.le_add_left _ _).trans hroom.1
  have hrealRoom : 2*(x t).tailSize ≤ (y.n-1-(r+2))*(x t).a := by
    rw [Nat.sub_sub,Nat.sub_mul]
    exact Nat.le_sub_of_add_le hroom.1
  have hstrip := horizontal_rowLift z.strip z.i (z.pick_cap y)
  have hreal := hReal (x t) (j t) y.n y.rho (by omega) hcap' hrealRoom hstrip
  have hstepRoom : (x t).tailSize+(x t).second+(1+(r+2))*(x t).a ≤ y.n*(x t).a := by
    have he : (x t).second ≤ (x t).tailSize := by
      rw [Configuration.tailSize,Fin.sum_univ_succ]
      exact Nat.le_add_right _ _
    omega
  have hv : ∀ i, y.z.v i ≤ y.z.v 0 := fun i ↦ y.z.strict.antitone (Fin.zero_le i)
  have hLocal' : exp (objective (parts (r+2) (x t).a 2) (-(-y.u)) (shiftedLoads y.rho) y.z.v + (-y.u)*y.n -
    C*log (x t).a) ≤ layer (x t) y.n y.rho := by
    change exp (objective (parts (r+2) (x t).a 2) y.u y.sample.w y.z.v - y.u*y.n - C*log (x t).a) ≤
      layer (x t) y.n y.rho at hL'
    simpa only [neg_neg,neg_mul,sub_eq_add_neg,RoundedCount.sample_w] using hL'
  exact realized_row_step (x t) (j t) y.n z.σ z.i y.z.v (-y.u) C ht.1 (lt_of_lt_of_le ht.2 (min_le_right _ _))
    z.strip z.maximum (z.pick_cap y) hcap' hstepRoom hreal y.z.neg hv (neg_nonneg.mpr y.tilt.2) hpay.1
    hLocal' (hpay.2.trans hroom.2)

private theorem eventually_unshift {P : ℕ → Prop} (N : ℕ)
    (h : ∀ᶠ n in atTop, P (n+N)) : ∀ᶠ n in atTop, P n := by
  obtain ⟨c,hc⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨c+N,fun n hn ↦ ?_⟩
  have hc' := hc (n-N) (by omega)
  simpa only [Nat.sub_add_cancel (show N ≤ n by omega)] using hc'

/-- The comparable radial-degree regime of the sparse shift argument. -/
theorem sparse_step_eventually {r : ℕ} (hLocal : LocalCountInput r) (hReal : LayerRealizationInput r)
    (s : ℕ → Configuration r) (j : ℕ → ℕ)
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hLegal : ∀ᶠ n in atTop, (s n).Legal)
    (hR : Tendsto (fun n ↦ (s n).scale/((s n).a:ℝ)) atTop (𝓝 0))
    (hj : ∀ᶠ n in atTop, (s n).a ≤ j n ∧ j n < min (s n).b (s n).second)
    (hcap : ∀ᶠ n in atTop, (s n).a ≤ 3*(Uncapped.radialDegree (s n) (j n)+(s n).tail))
    (hdk : ∃ K : ℝ, ∀ᶠ n in atTop, (Uncapped.radialDegree (s n) (j n):ℝ) ≤ K*(s n).k) :
    ∀ᶠ n in atTop, StepEstimate (s n) (j n) := by
  obtain ⟨K,hK⟩ := hdk
  let L := max 1 K
  let J := 3*(L+(r:ℝ)+1)
  let D := 4*(L+(r:ℝ)+1)+(r+2:ℝ)
  have hL : 1 ≤ L := le_max_left _ _
  have hJ : 1 ≤ J := by unfold J; linarith only [hL,Nat.cast_nonneg (α:=ℝ) r]
  have hD : 1 ≤ D := by unfold D; linarith only [hL,Nat.cast_nonneg (α:=ℝ) r]
  have hRows : ∀ᶠ n in atTop, ((s n).a:ℝ) ≤ J*(s n).k ∧ (s n).m+(r+2:ℝ) ≤ D*(s n).k := by
    filter_upwards [hK,hj,hcap] with n hk hj' hc
    have hk₁ : 1 ≤ (s n).k := (by norm_num : (1:ℝ) ≤ 2).trans (hn n).2.1
    have hk' := hk.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (zero_le_one.trans hk₁))
    obtain ⟨h₁,h₂⟩ := comparable_rows (s n) (j n) (hn n) hj'.2 hc hk'
    exact ⟨h₁,by unfold D; linarith only [h₂,mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ (r+2:ℝ) by positivity)]⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hLegal.and hj)
  let x (t : ℕ) := s (t+N)
  let k (t : ℕ) := j (t+N)
  have hs (t : ℕ) := hN (t+N) (Nat.le_add_left _ _)
  let p (t : ℕ) : RowPlan (x t) (k t) := (rowPlan_exists (x t) (k t) (hs t).1 (hs t).2.1
    (lt_of_lt_of_le (hs t).2.2 (min_le_right _ _))).some
  have hShift := tendsto_add_atTop_nat N
  have ha₁ : Tendsto (fun n ↦ (x n).a) atTop atTop := ha.comp hShift
  have hR₁ : Tendsto (fun n ↦ (x n).scale/((x n).a:ℝ)) atTop (𝓝 0) := hR.comp hShift
  have hRows₁ : ∃ J D : ℝ, 1 ≤ J ∧ 1 ≤ D ∧
      ∀ᶠ n in atTop, ((x n).a:ℝ) ≤ J*(x n).k ∧ (x n).m+(r+2:ℝ) ≤ D*(x n).k :=
    ⟨J,D,hJ,hD,hShift.eventually hRows⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_pick x k p ha₁ hR₁ (Eventually.of_forall fun t ↦ (hs t).2.1) hRows₁)
  let q (t : ℕ) : (p (t+T)).Pick 1 := (hT (t+T) (Nat.le_add_left _ _)).some
  have hShift₂ := tendsto_add_atTop_nat T
  have h₂ : ∀ᶠ t in atTop, StepEstimate (x (t+T)) (k (t+T)) :=
    picked_step_eventually hLocal hReal (fun t ↦ x (t+T)) (fun t ↦ k (t+T)) (fun t ↦ p (t+T)) q
      (ha₁.comp hShift₂) (Eventually.of_forall fun t ↦ (hs (t+T)).1) (hR₁.comp hShift₂)
      (Eventually.of_forall fun t ↦ (hs (t+T)).2) ⟨J,D,hJ,hD,hShift₂.eventually (hShift.eventually hRows)⟩
  exact eventually_unshift N (eventually_unshift T h₂)

end
end Foulkes.FixedScale.ShiftSparse
