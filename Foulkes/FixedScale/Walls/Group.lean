import Foulkes.FixedScale.Walls.Compare

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls
noncomputable section
variable {r : ℕ} (s : CaseSequence r)

def sameRow (i j : Fin (r+3)) : Prop :=
  Tendsto (fun t => weight (s t) j / weight (s t) i) atTop (𝓝 1)

variable {s} {i j k : Fin (r+3)}

theorem sameRow.refl (s : CaseSequence r) (i) : sameRow s i i := by
  simp only [sameRow,div_self (weight_pos _ _).ne']
  exact tendsto_const_nhds

theorem sameRow.symm (h : sameRow s i j) : sameRow s j i := by
  unfold sameRow at *
  simpa only [inv_div,inv_one] using h.inv₀ (by norm_num)

theorem sameRow.trans (h : sameRow s i j) (h' : sameRow s j k) : sameRow s i k := by
  unfold sameRow at *
  have H := h'.mul h
  simpa only [one_mul,div_mul_div_cancel₀ (weight_pos _ _).ne'] using H

def rowGroup (s : CaseSequence r) : Subgroup (Perm (Fin (r+3))) where
  carrier := {σ | ∀ i, sameRow s i (σ i)}
  one_mem' := fun i => sameRow.refl s i
  mul_mem' := fun {σ τ} hσ hτ i => (hτ i).trans (hσ (τ i))
  inv_mem' := by
    intro σ hσ i
    exact (by simpa using (hσ (σ.symm i)).symm : sameRow s i (σ.symm i))

theorem sameRow.swap (h : sameRow s i j) : Equiv.swap i j ∈ rowGroup s := by
  intro k
  by_cases hi : k=i
  · simpa [hi] using h
  by_cases hj : k=j
  · simpa [hj] using h.symm
  rw [swap_apply_of_ne_of_ne hi hj]
  exact sameRow.refl _ _

def RowLimits (s : CaseSequence r) : Prop :=
  ∀ i j : Fin (r+3), i < j → ∃ x : ℝ,
    Tendsto (fun t => weight (s t) j / weight (s t) i) atTop (𝓝 x) ∧ x ≤ 1

theorem row_subsequence (s : CaseSequence r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ RowLimits (s ∘ φ) := by
  let f (t : ℕ) (i j : Fin (r+3)) := min 1 (weight (s t) j/weight (s t) i)
  have hp : ∀ᶠ t in atTop, f t ∈ Set.Icc (fun _ _ => (0:ℝ)) (fun _ _ => (1:ℝ)) :=
    Eventually.of_forall fun t =>
      ⟨fun i j => le_min zero_le_one (div_nonneg (weight_pos _ _).le (weight_pos _ _).le),
       fun i j => min_le_left _ _⟩
  obtain ⟨M,hM,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hp.frequently
  refine ⟨φ,hφ,fun i j hij => ⟨M i j,?_,hM.2 i j⟩⟩
  apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j).congr'
  exact Eventually.of_forall fun t =>
    min_eq_right ((div_le_one (weight_pos _ _)).mpr (weight_sorted _ hij.le))

variable {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
    {A δ : ℝ}

theorem sameRow.near (h : sameRow s i j) (ha : ∀ᶠ t in atTop, (Z t).Regular A)
    (hδ : 0 < δ) (hij : i < j) :
    ∀ᶠ t in atTop, (Z t).v i - (Z t).v j ≤ δ/2*(Z t).inverseLength i ∧
      (Z t).inverseLength j ≤ 2*(Z t).inverseLength i := by
  unfold sameRow at h
  have he : Tendsto (fun t => 32*A*(1-weight (s t) j/weight (s t) i)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub h).const_mul (32*A)
  filter_upwards [ha,h.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    he.eventually (ge_mem_nhds (by positivity : 0 < δ/8))] with t hz hw hg hd
  exact (Z t).near_radius hz hij hw hg hd

theorem sameRow.disk (h : sameRow s i j) (ha : ∀ᶠ t in atTop, (Z t).Regular A)
    (hδ : 0 < δ) :
    ∀ᶠ t in atTop, |(Z t).v j - (Z t).v i| ≤ δ/2*(Z t).inverseLength i ∧
      (Z t).inverseLength j ≤ 2*(Z t).inverseLength i := by
  rcases lt_trichotomy i j with hij|hij|hij
  · filter_upwards [ha,h.near ha hδ hij] with t ht hu
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ((Z t).v_strict ht hij))]
    exact hu
  · subst j
    filter_upwards with t
    have hh := (Z t).inverseLength_pos i
    rw [sub_self,abs_zero]
    exact ⟨by positivity,by linarith⟩
  · filter_upwards [ha,h.symm.near ha hδ hij] with t ht hu
    rw [abs_of_pos (sub_pos.mpr ((Z t).v_strict ht hij))]
    have hm := (Z t).inverseLength_mono hij.le
    exact ⟨hu.1.trans (mul_le_mul_of_nonneg_left hm (by positivity)),
      by linarith only [hm,(Z t).inverseLength_pos i]⟩

end
end Foulkes.FixedScale.LargeBox
