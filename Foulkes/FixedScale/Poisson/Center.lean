import Foulkes.FixedScale.Poisson.Phase

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
    {i : Fin (r+3)} {A : ℝ}

theorem GrowsOutside.blank_cube (h : GrowsOutside B Z) (v : Phases r) :
    Tendsto (fun t => N t * (Z t).diagonalCube ((Z t).scale (blank B v) 0)
      (spatialPhase ((Z t).scale (blank B v)))) atTop (𝓝 0) := by
  have ht (i) : Tendsto (fun t => |blank B v i|^3 / √((Z t).massScale i)) atTop (𝓝 0) := by
    by_cases hi : i ∈ B
    · simp [blank,hi]
    exact (tendsto_const_nhds (x:=|blank B v i|^3)).div_atTop (tendsto_sqrt_atTop.comp (h i hi))
  simp_rw [scaled_cube]
  simpa using tendsto_finsetSum (univ : Finset (Fin (r+3))) (fun i _ => ht i)

theorem blank_scale {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (B : Finset (Fin (r+3))) (v : Phases r) (h₀ : 0 ∉ B) :
    z.scale (blank B v) 0 = z.scale v 0 ∧
    spatialPhase (z.scale (blank B v)) = blank B (spatialPhase (z.scale v)) := by
  refine ⟨by simp [scale_eval,blank,h₀],?_⟩
  funext i
  cases i using Fin.cases with
  | zero => simp [spatialPhase,blank]
  | succ i => by_cases hi : i.succ ∈ B <;> simp [spatialPhase,scale_eval,blank,hi]

theorem TailProfile.center_limit (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (v : Phases r) {q : ℝ}
    (hq : Tendsto (fun t => (Z t).halfForm (blank B v)) atTop (𝓝 q)) :
    Tendsto (fun t => (Z t).centeredLog ((Z t).scale v 0) (spatialPhase ((Z t).scale v))) atTop
      (𝓝 (-(q:ℂ) + ∑ i ∈ B, (((L i:ℝ)+1):ℂ)*jump (tailPhase L v i))) := by
  let w := blank B v
  have herr : Tendsto (fun t => (Z t).centeredLog ((Z t).scale w 0)
      (spatialPhase ((Z t).scale w)) + Complex.ofReal ((Z t).halfForm w)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto
        (fun t => thirdBound r A * (N t * (Z t).diagonalCube ((Z t).scale w 0)
          (spatialPhase ((Z t).scale w)))) atTop (𝓝 0) from by
        simpa using ((h.scales Z ha).blank_cube v).const_mul (thirdBound r A))
    filter_upwards [hz] with t ht
    simp only [halfForm,Complex.ofReal_div,Complex.ofReal_ofNat,← mul_assoc]
    exact (Z t).log_gaussian _ _ ht rfl
  have hl := (herr.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hq)).add
    (h.jump_limit ha hz v B Subset.rfl)
  simp only [w,Function.comp_def,add_sub_cancel_right,zero_sub] at hl
  apply hl.congr
  intro t
  rw [(blank_scale (Z t) B v (h.no_zero ha)).1,(blank_scale (Z t) B v (h.no_zero ha)).2]
  abel

theorem TailProfile.adjustment_limit (Z : ∀ t, Saddle (s t) (N t) (D t)) (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (v : Phases r) (σ : rowGroup s) :
    Tendsto (fun t => adjustment (s t) (spatialPhase ((Z t).scale v) ∘ σ.val.symm))
      atTop (𝓝 (∑ i ∈ B, tailPhase L v i)) := by
  have ht (i : Fin (r+3)) : Tendsto (fun t => spatialPhase ((Z t).scale v) (σ.val.symm i) *
      (weight (s t) i-extraction (s t) i)) atTop (𝓝 (if i ∈ B then tailPhase L v i else 0)) := by
    by_cases hi : i ∈ B
    · rw [ite_eq_left hi,show σ.val.symm i = i by rw [Equiv.symm_apply_eq,h.fixes ha σ i hi]]
      simp_rw [h.frozen i hi]
      simpa using (h.phase_limit Z ha hi v).mul ((h.weight_limit ha hi).sub_const (L i:ℝ))
    rw [ite_eq_right hi]
    have hj : σ.val.symm i ∉ B := by
      intro he
      have ht := h.fixes ha σ _ he
      rw [Equiv.apply_symm_apply] at ht
      exact hi (ht ▸ he)
    have hu : Tendsto (fun t => spatialPhase ((Z t).scale v) (σ.val.symm i)) atTop (𝓝 0) := by
      have hg := (h.scales Z ha) _ hj
      generalize σ.val.symm i = j at hg ⊢
      cases j using Fin.cases with
      | zero => simp [spatialPhase]
      | succ j =>
        apply squeeze_zero_norm (fun t => by simpa [spatialPhase] using (Z t).size_scale v j.succ)
        exact (tendsto_const_nhds (x:=|v j.succ|)).div_atTop (tendsto_sqrt_atTop.comp hg)
    refine squeeze_zero_norm (fun t => ?_) (show Tendsto
        (fun t => ‖spatialPhase ((Z t).scale v) (σ.val.symm i)‖ * (totalShift r+1)) atTop (𝓝 0)
        from by simpa using hu.norm.mul_const (totalShift r+1))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using adjustment_bound (s t) i) (norm_nonneg _)
  simpa only [adjustment,Function.comp_apply,← sum_filter,filter_mem_eq_inter,univ_inter]
    using tendsto_finsetSum univ (fun i _ => ht i)

end
end Foulkes.FixedScale.LargeBox
