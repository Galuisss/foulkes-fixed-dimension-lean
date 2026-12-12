import Foulkes.FixedScale.Walls.Principal

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls MeasureTheory Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {A : ℝ}
    {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}

def Saddle.scaledCenter {n d : ℕ} {x : Configuration r} (z : Saddle x n d) (v : Phases r)
    (p : Fin (r+3) → ℂ) :=
  z.complexCenter (z.scale v 0) (spatialPhase (z.scale v)) p

theorem RowLimits.log_stable (hr : RowLimits s) (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (v : Phases r) (σ : rowGroup s) :
    Tendsto (fun t => (Z t).scaledCenter v ((Z t).basePoint ∘ σ.val) -
      (Z t).centeredLog ((Z t).scale v 0) (spatialPhase ((Z t).scale v))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun u => u*perturbation r A*(∑ i,(v i)^2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun u => u*perturbation r A*(∑ i,(v i)^2)) := by fun_prop
    simpa using hc.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0) |>.tendsto
  obtain ⟨δ,⟨hδ,hg⟩,hd⟩ := ((hr.cluster h).and (ht.eventually (gt_mem_nhds hε))).exists
  filter_upwards [h,hg] with t ha hc
  rw [dist_zero_right]
  have he := (Z t).log_move ha hδ.toSmall ((Z t).cluster_mem hδ.pos hc σ)
    ((Z t).scale v 0) (spatialPhase ((Z t).scale v)) rfl
  rw [mul_assoc _ (N t:ℝ),(Z t).scaled_diagonal] at he
  exact he.trans_lt hd

theorem RowLimits.exp_stable (hr : RowLimits s) (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (v : Phases r) (σ : rowGroup s) {w : ℂ}
    (hw : Tendsto (fun t => Complex.exp ((Z t).centeredLog ((Z t).scale v 0)
      (spatialPhase ((Z t).scale v)))) atTop (𝓝 w)) :
    Tendsto (fun t => Complex.exp ((Z t).scaledCenter v ((Z t).basePoint ∘ σ.val)))
      atTop (𝓝 w) := by
  have he := ((hr.log_stable h v σ).cexp).mul hw
  simpa only [← Complex.exp_add,sub_add_cancel,Complex.exp_zero,one_mul] using he

theorem Growing.adjustment_perm_zero (hg : Growing Z) (v : Phases r) (σ : Perm (Fin (r+3))) :
    Tendsto (fun t => adjustment (s t) (spatialPhase ((Z t).scale v) ∘ σ)) atTop (𝓝 0) := by
  have hi (i : Fin (r+3)) : Tendsto (fun t => spatialPhase ((Z t).scale v) (σ i) *
      (weight (s t) i-extraction (s t) i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (show Tendsto
        (fun t => ‖spatialPhase ((Z t).scale v) (σ i)‖ * (totalShift r+1)) atTop (𝓝 0) from by
        simpa using (hg.spatial_zero v (σ i)).norm.mul_const (totalShift r+1))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using adjustment_bound (s t) i) (norm_nonneg _)
  simpa only [adjustment,Function.comp_apply,sum_const_zero] using tendsto_finsetSum univ (fun i _ => hi i)

theorem mean_limit {G : Subgroup (Perm (Fin (r+3)))} (v : Phases r) {w : ℂ}
    (hw : ∀ σ : G, Tendsto (fun t =>
      (Z t).analyticKernel ((Z t).scale v) ((Z t).basePoint ∘ σ.val)) atTop (𝓝 w)) :
    Tendsto (fun t => (Z t).averagedKernel G ((Z t).scale v)) atTop (𝓝 w) := by
  have ht := (tendsto_finsetSum univ (fun σ _ => hw σ)).div_const (Fintype.card G:ℂ)
  have hc : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [averagedKernel,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hc] using ht

theorem Growing.mean_limit (hg : Growing Z) (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (hr : RowLimits s) (v : Phases r) {q : ℝ}
    (hq : Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 q)) :
    Tendsto (fun t => (Z t).averagedKernel (rowGroup s) ((Z t).scale v)) atTop (𝓝 (exp (-q):ℂ)) := by
  apply LargeBox.mean_limit
  intro σ
  have hu := hr.exp_stable h v σ ((kernel_limit Z h hg v hq).congr'
    ((hg.in_domain v).mono fun t ht => Set.indicator_of_mem ht _))
  have he := ((Complex.continuous_ofReal.tendsto 0).comp (hg.adjustment_perm_zero v σ.val.symm))
  have hm := hu.mul ((he.const_mul Complex.I).cexp)
  simp only [Function.comp_def,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at hm
  simp only [analyticKernel,complexAdjustment_permute,Complex.exp_add]
  exact hm

end
end Foulkes.FixedScale.LargeBox
