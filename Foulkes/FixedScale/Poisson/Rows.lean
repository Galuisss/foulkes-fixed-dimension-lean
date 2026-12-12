import Foulkes.FixedScale.Poisson.Profile
import Foulkes.FixedScale.Walls.Principal

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
    {i j : Fin (r+3)}

theorem TailProfile.last (h : TailProfile s B L) (hi : i ∈ B) (hij : i ≤ j) : j ∈ B := by
  by_contra hj
  obtain ⟨t,ht⟩ := ((h.grows j hj).eventually (eventually_gt_atTop (L i))).exists
  rw [← h.frozen i hi t] at ht
  exact ht.not_ge (Nat.add_le_add ((s t).sorted hij)
    ((Foulkes.Finite.weightStaircase_strictAnti _).antitone hij))

theorem TailProfile.no_zero (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop) :
    0 ∉ B := by
  intro hz
  let k := ∑ i, L i
  obtain ⟨t,ht⟩ := (ha.eventually (eventually_gt_atTop k)).exists
  have he : (s t).a*(s t).b ≤ k := by
    rw [← (s t).size]
    apply sum_le_sum
    intro i _
    rw [← h.frozen i (h.last hz (Fin.zero_le _)) t]
    exact Nat.le_add_right _ _
  exact ht.not_ge ((Nat.le_mul_of_pos_right _ (by have := (s t).a_ge_two;have := (s t).a_le_b;omega)).trans he)

theorem TailProfile.fixes (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop) :
    Fixes B (rowGroup s) := by
  intro σ i hi
  have hw := h.weight_limit ha hi
  have hs : sameRow s i (σ.val i) := σ.property i
  unfold sameRow at hs
  have ht : Tendsto (fun t => weight (s t) (σ.val i)) atTop (𝓝 ((L i:ℝ)+1)) := by
    simpa only [div_mul_cancel₀ _ (weight_pos _ _).ne',one_mul] using hs.mul hw
  have hj : σ.val i ∈ B := by
    by_contra hn
    exact not_tendsto_atTop_of_tendsto_nhds ht (h.weight_grows ha hn)
  have he := tendsto_nhds_unique ht (h.weight_limit ha hj)
  exact h.strict.injOn hj hi (by exact_mod_cast (add_right_cancel he).symm)

theorem count_grows (Z : ∀ t, Saddle (s t) (N t) (D t))
    (ha : Tendsto (fun t => (s t).a) atTop atTop) :
    Tendsto (fun t => (N t:ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_atTop_mono (fun t => (Z t).hn) ha)

theorem TailProfile.scales (Z : ∀ t, Saddle (s t) (N t) (D t))
    (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop) :
    GrowsOutside B Z := by
  intro i hi
  have hn := count_grows Z ha
  have hw := h.weight_grows ha hi
  cases i using Fin.cases with
  | zero => exact hn
  | succ i =>
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hn.eventually (eventually_ge_atTop (2*b)),
      hw.eventually (eventually_ge_atTop (2*b))] with t ht he
    change b ≤ (N t:ℝ)*(weight (s t) i.succ/(weight (s t) i.succ+N t))
    rw [← mul_div_assoc,le_div_iff₀ (add_pos (weight_pos _ _) (Z t).n_pos)]
    linarith only [mul_le_mul_of_nonneg_right ht (weight_pos (s t) i.succ).le,
      mul_le_mul_of_nonneg_right he (Z t).n_pos.le]

theorem TailProfile.length_limit (Z : ∀ t, Saddle (s t) (N t) (D t))
    (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop) (hi : i ∈ B) :
    Tendsto (fun t => (Z t).length i) atTop (𝓝 1) := by
  simpa only [length,add_zero] using ((h.weight_limit ha hi).div_atTop (count_grows Z ha)).const_add 1

theorem TailProfile.mass_limit (Z : ∀ t, Saddle (s t) (N t) (D t))
    (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop) (hi : i ∈ B) :
    Tendsto (fun t => (Z t).massScale i) atTop (𝓝 ((L i:ℝ)+1)) := by
  have ht := (h.weight_limit ha hi).div (h.length_limit Z ha hi) one_ne_zero
  rw [div_one] at ht
  apply ht.congr
  intro t
  apply (div_eq_iff ((Z t).length_pos i).ne').mpr
  cases i using Fin.cases with
  | zero => exact (h.no_zero ha hi).elim
  | succ i => exact ((Z t).mass_time_length i).symm

end
end Foulkes.FixedScale.LargeBox
