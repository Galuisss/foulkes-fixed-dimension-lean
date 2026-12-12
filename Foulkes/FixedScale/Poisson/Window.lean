import Foulkes.FixedScale.Poisson.Envelope

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle MeasureTheory
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {i : Fin (r+3)}

def window (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) : Set (Phases r) :=
  {v | ∀ i ∈ B, |v i| ≤ π*√((L i:ℝ)+1)}

theorem outside_boundary (L : Fin (r+3) → ℕ) :
    ∀ᵐ v : Phases r, ∀ i, |v i| ≠ π*√((L i:ℝ)+1) := by
  rw [ae_all_iff]
  intro i
  let a := π*√((L i:ℝ)+1)
  have he (x : ℝ) : ∀ᵐ v : Phases r, v i ≠ x :=
    Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i x
  filter_upwards [he a,he (-a)] with v hp hn
  rcases le_total 0 (v i) with hv|hv
  · rw [abs_of_nonneg hv]; exact hp
  rw [abs_of_nonpos hv]
  exact fun hh => hn (neg_eq_iff_eq_neg.mp hh)

theorem TailProfile.width_two (Z : ∀ t, Saddle (s t) (N t) (D t))
    (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    {j : Fin (r+2)} (hj : j.succ ∈ B) :
    ∀ᶠ t in atTop, (Z t).width j = 2 := by
  have ht := (h.weight_limit ha hj).div_atTop (count_grows Z ha)
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with t he
  have hn := (Z t).n_pos
  have hl := (div_le_one hn).mp he
  have hu : ((Z t).cap j:ℝ) ≤ 1 :=
    (Nat.floor_le (div_nonneg (weight_pos _ _).le (by positivity : 0 ≤ 2*(N t:ℝ)))).trans
      ((div_le_one (by positivity)).mpr (by linarith))
  have hm : (Z t).cap j ≤ 1 := by exact_mod_cast hu
  unfold width;omega

theorem TailProfile.in_window (Z : ∀ t, Saddle (s t) (N t) (D t))
    (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop) (v : Phases r)
    (hv : ∀ i, |v i| ≠ π*√((L i:ℝ)+1)) :
    ∀ᶠ t in atTop, (Z t).scale v ∈ (Z t).domain ↔ v ∈ window B L := by
  have hi : ∀ᶠ t in atTop, ∀ i ∈ B,
      |(Z t).scale v i| ≤ π ↔ |v i| ≤ π*√((L i:ℝ)+1) := by
    simp only [eventually_all]
    intro i hj
    have ht := (h.size_limit Z ha hj).const_mul π
    have he (t) : |(Z t).scale v i| ≤ π ↔ |v i| ≤ π * (Z t).sizes i := by
      rw [scale_eval,abs_div,abs_of_pos ((Z t).sizes_pos _),div_le_iff₀ ((Z t).sizes_pos _)]
    rcases lt_or_gt_of_ne (hv i) with hh|hh
    · exact (ht.eventually (le_mem_nhds hh)).mono fun t h' => (he t).trans (iff_of_true h' hh.le)
    · exact (ht.eventually (gt_mem_nhds hh)).mono fun t h' => (he t).trans
        (iff_of_false (not_le.mpr h') (not_le.mpr hh))
  have hu : ∀ᶠ t in atTop, ∀ i ∉ B, |v i|/√((Z t).massScale i) ≤ 1 := by
    simp only [eventually_all]
    intro i hj
    exact ((tendsto_const_nhds (x:=|v i|)).div_atTop
      (tendsto_sqrt_atTop.comp (h.scales Z ha _ hj))).eventually (ge_mem_nhds zero_lt_one)
  have hw : ∀ᶠ t in atTop, ∀ j : Fin (r+2), j.succ ∈ B → (Z t).width j = 2 := by
    simp only [eventually_all];exact fun _ hj => h.width_two Z ha hj
  filter_upwards [hi,hu,hw] with t ht hh he
  refine ⟨fun h₀ i hj => (ht i hj).mp (h₀.1 i),fun h₀ => ?_⟩
  have hc (i) : |(Z t).scale v i| ≤ π := by
    by_cases hj : i ∈ B
    · exact (ht i hj).mpr (h₀ i hj)
    exact ((Z t).size_scale v i).trans ((hh i hj).trans (by linarith [pi_gt_three]))
  refine ⟨hc,?_⟩
  intro j
  by_cases hj : j.succ ∈ B
  · rw [he j hj,spatialPhase,Fin.cons_succ,Nat.cast_ofNat]
    linarith only [hc j.succ,pi_lt_four]
  have hk := hh j.succ hj
  rw [← abs_of_pos (sqrt_pos.mpr ((Z t).massScale_pos j.succ)),← abs_div,
    ← (Z t).span_scale,abs_mul,abs_of_pos ((Z t).span_pos j)] at hk
  linarith only [hk,mul_le_mul_of_nonneg_right ((Z t).width_le_span j)
    (abs_nonneg (spatialPhase ((Z t).scale v) j.succ))]

end
end Foulkes.FixedScale.LargeBox
