import Foulkes.FixedScale.LargeBox.Weyl

namespace Foulkes.FixedScale.LargeBox
open Finset Real MeasureTheory Filter Topology
noncomputable section
variable {r : ℕ}

def totalShift (r : ℕ) := ∑ i, offset r i

theorem adjustment_bound (x : Configuration r) (i : Fin (r+3)) :
    |weight x i-extraction x i| ≤ totalShift r+1 := by
  let f := fun j => (x.rows j:ℝ)+offset r j-weight x j
  have hf (j) : 0 ≤ f j :=
    sub_nonneg.mpr (mul_le_of_le_one_right
      (add_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (offset_range j).1)) (rescale_le x))
  have hs : ∑ j, f j = totalShift r := by
    have h₁ : ∑ j, (x.rows j:ℝ) = (x.a:ℝ)*x.b := by exact_mod_cast x.size
    unfold f totalShift
    rw [sum_sub_distrib,sum_add_distrib,h₁,weight_sum]; ring
  have hu : f i ≤ totalShift r :=
    (single_le_sum (f:=f) (fun j _ => hf j) (mem_univ _)).trans_eq hs
  have he : weight x i-extraction x i = 1-f i := by
    simp only [extraction,Nat.cast_add,f,offset]; ring
  rw [he]
  exact abs_le.mpr ⟨by linarith,by linarith [hf i]⟩

variable {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {A : ℝ}

def Separated (Z : ∀ t, Saddle (s t) (N t) (D t)) : Prop :=
  ∀ i j, i < j → Tendsto (fun t => (Z t).variation i j) atTop (𝓝 0)

theorem Growing.spatial_zero (hg : Growing Z) (v : Phases r) (i : Fin (r+3)) :
    Tendsto (fun t => spatialPhase ((Z t).scale v) i) atTop (𝓝 0) := by
  cases i using Fin.cases with
  | zero => simpa only [spatialPhase,Fin.cons_zero] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  | succ i =>
    apply squeeze_zero_norm (fun t => by simpa [spatialPhase] using (Z t).size_scale v i.succ)
    exact (tendsto_const_nhds (x:=|v i.succ|)).div_atTop (Real.tendsto_sqrt_atTop.comp (hg i.succ))

theorem Growing.adjustment_zero (hg : Growing Z) (v : Phases r) :
    Tendsto (fun t => adjustment (s t) (spatialPhase ((Z t).scale v))) atTop (𝓝 0) := by
  have hi (i : Fin (r+3)) : Tendsto (fun t => spatialPhase ((Z t).scale v) i *
      (weight (s t) i-extraction (s t) i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (show Tendsto
        (fun t => ‖spatialPhase ((Z t).scale v) i‖ * (totalShift r+1)) atTop (𝓝 0) from by
        simpa using (hg.spatial_zero v i).norm.mul_const (totalShift r+1))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using adjustment_bound (s t) i) (norm_nonneg _)
  simpa only [adjustment,sum_const_zero] using tendsto_finsetSum univ (fun i _ => hi i)

theorem Separated.pair_limit (h : ∀ᶠ t in atTop, (Z t).Regular A) (hs : Separated Z)
    (v : Phases r) {i j : Fin (r+3)} (hij : i < j) :
    Tendsto (fun t => (Z t).pair ((Z t).scale v) i j) atTop (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' (h.mono fun t ht => (Z t).pair_bound ht v hij)
  simpa using (hs i j hij).const_mul ‖v‖

theorem phase_limit (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z) (hs : Separated Z)
    (v : Phases r) :
    Tendsto (fun t => (Z t).phaseError ((Z t).scale v)) atTop (𝓝 1) := by
  have h₁ := tendsto_finsetProd (univ : Finset (Fin (r+3))) (fun i _ =>
    tendsto_finsetProd (Ioi i) (fun j hj => hs.pair_limit h v (mem_Ioi.mp hj)))
  have h₂ : Continuous Saddle.chord :=
    (continuous_const.mul Complex.continuous_ofReal).cexp
  simpa [Saddle.phaseError,Function.comp_def] using
    h₁.mul (h₂.continuousAt.tendsto.comp (hg.adjustment_zero v))

end
end Foulkes.FixedScale.LargeBox
