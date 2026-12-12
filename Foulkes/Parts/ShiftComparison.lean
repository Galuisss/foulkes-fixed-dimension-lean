import Foulkes.Parts.SourceUpper
import Foulkes.Parts.ShortComparison

open Filter Topology
namespace Foulkes.FixedScale.Parts
open Finset
noncomputable section
variable {r : ℕ}

/-- A nonsingleton layer pays for a shell at the same spatial tilt. -/
structure LayerEstimate (x : Configuration r) (j : ℕ) where
  v : ℕ
  ρ : Fin (r+2) → ℕ
  cap : v ≤ j+1
  room : x.tailSize + x.second + (1+(r+2))*x.a ≤ v*x.a
  strip : Horizontal (fun i => x.rows i.succ) ρ (j+1-v)
  realized : layer x v ρ ≤ targetLayers x j
  pressure : ℝ
  α : Fin (r+2) → ℝ
  σ : Fin (r+2) → ℕ
  shell : Horizontal (fun i => x.rows i.succ) σ (j+1)
  cost : ℝ
  loss : ℝ
  entropy : Real.exp (pressure + ∑ i, α i * ρ i - cost) ≤ layer x v ρ
  upper : sourceShells x j ≤ Real.exp (pressure + ∑ i, α i * σ i + loss)
  gain : cost + loss ≤ ∑ i, α i * ((ρ i:ℝ) - σ i)

/-- For a long second row the extra two-box contribution absorbs both
the count and size cutoff errors. -/
structure ExtraTerm (x : Configuration r) (j : ℕ) where
  η : Fin (r+1) → ℕ
  strip : Horizontal (fun i => x.rows i.succ.succ) η 2
  pressure : ℝ
  cost : ℝ
  loss : ℝ
  saving : ℝ
  lower : Real.exp (pressure - cost) ≤ shiftTerm x (x.second-(j+1)+1) η
  cutoff : commonTerm x j + shiftTerm x (x.second-(j+1)+1) η - targetLayers x j ≤
    Real.exp (pressure + loss - saving)
  gain : cost + loss ≤ saving

inductive StepEstimate (x : Configuration r) (j : ℕ) : Prop
  | absorb (h : LayerEstimate x j)
  | extra (h : ExtraTerm x j)

theorem step_comparison {x : Configuration r} {j : ℕ} (hx : x.Legal)
    (hj : x.a ≤ j) (hm : j < min x.b x.second)
    (h : x.a ≤ 3 * (x.second-(j+1) + x.tail) → StepEstimate x j) : x.T j ≤ x.K j := by
  rw [T_shells x hx j hj,K_layers x hx j hj]
  change sourceShells x j ≤ targetLayers x j
  have hj' := lt_of_lt_of_le hm (min_le_right _ _)
  by_cases hs : 3 * (x.second-(j+1) + x.tail) < x.a
  · exact sourceShells_le_targetLayers_short x j hj hj' hs
  cases h (le_of_not_gt hs) with
  | absorb p =>
    refine p.upper.trans (le_trans (Real.exp_le_exp.mpr ?_)
      (p.entropy.trans p.realized))
    have hg := p.gain
    simp only [mul_sub,sum_sub_distrib] at hg
    linarith only [hg]
  | extra p =>
    have he : Real.exp (p.pressure + p.loss - p.saving) ≤ Real.exp (p.pressure - p.cost) :=
      Real.exp_le_exp.mpr (by linarith only [p.gain])
    linarith only [sourceShells_le_commonTerm x hx j hj hj',p.cutoff,he,p.lower]

/-- In the dense range a single first increment covers every shell.
The estimates allow polynomial prefactors of arbitrary fixed degree. -/
structure DenseEstimate (x : Configuration r) (C c : ℝ) where
  exponent : ℝ
  lower : Real.exp (exponent - C*Real.log x.a) ≤ targetLayers x x.a
  upper : ∀ j, x.a ≤ j → j < min x.b x.second →
    sourceShells x j ≤ Real.exp (exponent + C*Real.log x.a - c*x.hScale)

theorem dense_comparison {x : Configuration r} {C c : ℝ} (hx : x.Legal) (hn : x.Normal)
    (p : DenseEstimate x C c) (hH : (2*C+2)*Real.log x.a ≤ c*x.hScale) :
    x.sourceMultiplicity ≤ x.targetMultiplicity := by
  let u := Real.exp (p.exponent + C*Real.log x.a - c*x.hScale)
  have hsum : ∑ j ∈ Ico x.a x.b, x.T j ≤ ∑ j ∈ range x.second, u := by
    let f := fun j => if j < x.second then u else 0
    calc
      _ ≤ ∑ j ∈ Ico x.a x.b, f j := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ha,hb⟩ := mem_Ico.mp hj
        unfold f
        split_ifs with h
        · rw [T_shells x hx j ha]
          exact p.upper _ ha (lt_min hb h)
        · exact (x.T_vanish hx ha (le_of_not_gt h)).le
      _ = ∑ _j ∈ (Ico x.a x.b).filter (· < x.second), u := by rw [sum_filter]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ => (Real.exp_pos _).le)
  have hprod : ∑ _j ∈ range x.second, u ≤ x.K x.a := by
    rw [sum_const,card_range,nsmul_eq_mul,K_layers x hx x.a le_rfl]
    refine le_trans ?_ p.lower
    have hsec : (x.second:ℝ) ≤ (x.a:ℝ)^2 := by
      exact_mod_cast (show x.second ≤ x.a^2 from le_trans (Nat.le_add_left _ _) hx)
    refine (mul_le_mul_of_nonneg_right hsec (Real.exp_pos _).le).trans ?_
    have he : (x.a:ℝ)^2 = Real.exp (2*Real.log x.a) := by
      rw [two_mul,Real.exp_add,Real.exp_log x.a_pos,pow_two]
    rw [he,← Real.exp_add,Real.exp_le_exp]
    linarith only [hH]
  rw [← sub_nonneg,Configuration.increments,sum_sub_distrib,sub_nonneg]
  exact (hsum.trans hprod).trans (single_le_sum (f:=x.K)
    (fun j hj => x.K_nonneg hx (mem_Ico.mp hj).1) (mem_Ico.mpr ⟨le_rfl,hn.2.2.1⟩))

def ShiftInput (r : ℕ) : Prop :=
  ∀ s : CaseSequence r, Tendsto (fun n => (s n).a) atTop atTop →
    (∀ n, (s n).Normal) → Tendsto (fun n => (s n).m / ((s n).a:ℝ)^2) atTop (𝓝 0) →
    UpperBound (fun n => (s n).scale) (fun n => (s n).a) →
    Tendsto (fun n => (s n).hScale / Real.log (s n).a) atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      let x := s (φ n)
      Nonempty (DenseEstimate x C c) ∨
        ∀ j, x.a ≤ j → j < min x.b x.second →
          x.a ≤ 3 * (x.second-(j+1) + x.tail) → StepEstimate x j

theorem shift_comparison (bounds : ShiftInput r) {s : CaseSequence r}
    (ha : Tendsto (fun n => (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hm : Tendsto (fun n => (s n).m / ((s n).a:ℝ)^2) atTop (𝓝 0))
    (hR : UpperBound (fun n => (s n).scale) (fun n => (s n).a))
    (hH : Tendsto (fun n => (s n).hScale / Real.log (s n).a) atTop atTop) :
    ∀ᶠ n in atTop, (s n).sourceMultiplicity ≤ (s n).targetMultiplicity := by
  apply eventually_of_subseq
  intro φ hφ
  have ht := hφ.tendsto_atTop
  obtain ⟨ψ,hψ,C,c,hc,h⟩ := bounds (s ∘ φ) (ha.comp ht) (fun _ => hn _) (hm.comp ht)
    (hR.comp ht) (hH.comp ht)
  have hends := ht.comp hψ.tendsto_atTop
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [h,hends.eventually (Configuration.legal_eventually hm),
    (hH.comp hends).eventually (eventually_ge_atTop ((2*C+2)/c))] with n hcase hx hlarge
  let x := s (φ (ψ n))
  rcases hcase with h₂|hstep
  · apply dense_comparison hx (hn _) h₂.some
    have he := (div_le_div_iff₀ hc x.log_a_pos).mp hlarge
    exact he.trans_eq (mul_comm _ _)
  · exact x.comparison_of_increments hx (fun j hj hj' => step_comparison hx hj hj'
      (hstep _ hj hj'))

end
end Foulkes.FixedScale.Parts
