import Foulkes.FixedScale.Walls.Group

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {A δ : ℝ}

theorem admissible_small (r : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Admissible r A δ := by
  have ha := zero_lt_one.trans_le hA
  have hpos := damping_pos (r:=r) hA
  have hh (B C : ℝ) (hc : 0 < C) :
      ∀ᶠ δ in 𝓝[>] (0:ℝ), δ*B ≤ C := by
    have ht : Tendsto (fun δ : ℝ => δ*B) (𝓝[>] 0) (𝓝 0) := by
      simpa using! ((continuous_id.mul continuous_const : Continuous (fun δ : ℝ => δ*B)).continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
    exact ht.eventually (ge_mem_nhds hc)
  filter_upwards [self_mem_nhdsWithin,hh (32*A) 1 zero_lt_one,
    hh ((r:ℝ)+3+8*A*(r+3)) (A⁻¹/2) (by positivity),
    hh (perturbation r A) (damping r A/2) (by positivity)] with δ hd ha hb hc
  exact ⟨⟨hd,ha,hb⟩,hc⟩

theorem RowLimits.swaps (h : RowLimits s) (ha : ∀ᶠ t in atTop, (Z t).Regular A)
    (e : Fin (r+3) × Fin (r+3)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ t in atTop,
      e ∈ (Z t).closePairs (wallRadius r δ) → swap e.1 e.2 ∈ rowGroup s := by
  by_cases hij : e.1 < e.2
  · obtain ⟨u,hu,hle⟩ := h _ _ hij
    by_cases he : u = 1
    · subst u
      exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ =>
        sameRow.swap (i:=e.1) (j:=e.2) hu
    have hl : u < 1 := lt_of_le_of_ne hle he
    have ht : Tendsto (fun δ => edgeConstant r A * wallRadius r δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hc : Continuous (fun δ => edgeConstant r A * wallRadius r δ) := by
        unfold wallRadius; fun_prop
      simpa [wallRadius] using hc.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0) |>.tendsto
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (1-u)/2 by linarith))] with δ hd
    filter_upwards [ha,hu.eventually (gt_mem_nhds (show u < (u+1)/2 by linarith))] with t hz he'
    intro hm
    have hc := (Z t).gap_relative hz hij
    have hb := mul_le_mul_of_nonneg_left (mem_filter.mp hm).2 (edgeConstant_pos (r:=r) hz.one).le
    change edgeConstant r A * wallRadius r δ < (1-u)/2 at hd
    change weight (s t) e.2 / weight (s t) e.1 < (u+1)/2 at he'
    exact False.elim (by linarith only [hd,he',hc,hb])
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ he =>
      False.elim (hij (mem_pairs.mp (mem_filter.mp he).1))

theorem RowLimits.cluster (h : RowLimits s) (ha : ∀ᶠ t in atTop, (Z t).Regular A) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Admissible r A δ ∧
      ∀ᶠ t in atTop, (Z t).Cluster (rowGroup s) δ := by
  have hA := ha.exists.choose_spec.one
  filter_upwards [admissible_small r hA,eventually_all.mpr (h.swaps ha)] with δ hδ hs
  have hd := eventually_all.mpr fun (σ : rowGroup s) =>
    eventually_all.mpr fun i => sameRow.disk (σ.property i) ha hδ.pos
  refine ⟨hδ,?_⟩
  filter_upwards [hd,eventually_all.mpr hs] with t ht hu
  exact ⟨ht,hu⟩

end
end Foulkes.FixedScale.LargeBox
