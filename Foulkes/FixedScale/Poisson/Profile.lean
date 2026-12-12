import Foulkes.FixedScale.Poisson.Budget

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}

theorem integer_dichotomy (f : ℕ → ℕ) :
    Tendsto f atTop atTop ∨ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m, ∀ t, f (φ t) = m := by
  by_cases h : Tendsto f atTop atTop
  · exact Or.inl h
  right
  rw [tendsto_atTop] at h
  obtain ⟨m,hm⟩ := not_forall.mp h
  have he : ∃ᶠ t in atTop, ∃ k ∈ range m, f t = k :=
    (not_eventually.mp hm).mono fun t ht => ⟨_,mem_range.mpr (lt_of_not_ge ht),rfl⟩
  obtain ⟨k,_,hk⟩ := (frequently_exists_finset _).mp he
  obtain ⟨φ,hφ,ht⟩ := extraction_of_frequently_atTop hk
  exact ⟨φ,hφ,k,ht⟩

theorem limits_on (s : CaseSequence r) (P : Finset (Fin (r+3))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ P,
      Tendsto (fun t => extraction (s (φ t)) i) atTop atTop ∨
        ∀ t, extraction (s (φ t)) i = extraction (s (φ 0)) i := by
  induction P using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i P _ ih =>
    obtain ⟨φ,hφ,hh⟩ := ih
    rcases integer_dichotomy (fun t => extraction (s (φ t)) i) with ht|⟨ψ,hψ,k,hk⟩
    · refine ⟨φ,hφ,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|he
      · exact Or.inl ht
      · exact hh j he
    refine ⟨φ ∘ ψ,hφ.comp hψ,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|he
    · exact Or.inr fun t => (hk t).trans (hk 0).symm
    rcases hh j he with hg|hc
    · exact Or.inl (hg.comp hψ.tendsto_atTop)
    · exact Or.inr fun t => (hc _).trans (hc _).symm

structure TailProfile (s : CaseSequence r) (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) : Prop where
  frozen : ∀ i ∈ B, ∀ t, extraction (s t) i = L i
  grows : ∀ i ∉ B, Tendsto (fun t => extraction (s t) i) atTop atTop

theorem profile_subsequence (s : CaseSequence r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B L, TailProfile (s ∘ φ) B L := by
  obtain ⟨φ,hφ,h⟩ := limits_on s univ
  let B := univ.filter fun i => ∀ t, extraction (s (φ t)) i = extraction (s (φ 0)) i
  exact ⟨φ,hφ,B,extraction (s (φ 0)),⟨fun _ hi => (mem_filter.mp hi).2,
    fun i hi => (h i (mem_univ _)).resolve_right (fun hc => hi (mem_filter.mpr ⟨mem_univ _,hc⟩))⟩⟩

theorem TailProfile.comp (h : TailProfile s B L) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TailProfile (s ∘ φ) B L :=
  ⟨fun i hi _ => h.frozen i hi _,fun i hi => (h.grows i hi).comp hφ.tendsto_atTop⟩

theorem TailProfile.strict (h : TailProfile s B L) : StrictAntiOn L (↑B) := by
  intro i hi j hj hij
  rw [← h.frozen i hi 0,← h.frozen j hj 0]
  exact Nat.add_lt_add_of_le_of_lt ((s 0).sorted hij.le)
    (Foulkes.Finite.weightStaircase_strictAnti _ hij)

theorem scaled_weight (x : Configuration r) (i) :
    weight x i = ((extraction x i:ℝ)+1)*rescale x := by
  simp [weight,offset,extraction,add_assoc]

theorem rescale_limit (ha : Tendsto (fun t => (s t).a) atTop atTop) :
    Tendsto (fun t => rescale (s t)) atTop (𝓝 1) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hu : Tendsto (fun t => ((s t).a:ℝ)*(s t).b+totalShift r) atTop atTop := by
    apply tendsto_atTop_mono _ ht
    intro t
    have hb : (1:ℝ) ≤ (s t).b := by
      exact_mod_cast (show 1 ≤ (s t).b by have := (s t).a_ge_two;have := (s t).a_le_b;omega)
    exact (le_mul_of_one_le_right (s t).a_pos.le hb).trans (le_add_of_nonneg_right offset_sum.le)
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=totalShift r)).div_atTop hu)
  rw [sub_zero] at H
  apply H.congr
  intro t
  have hp : 0 < totalShift r := offset_sum
  change _ = ((s t).a:ℝ)*(s t).b/((s t).a*(s t).b+totalShift r)
  field_simp
  ring

theorem TailProfile.weight_limit (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    {i} (hi : i ∈ B) :
    Tendsto (fun t => weight (s t) i) atTop (𝓝 ((L i:ℝ)+1)) := by
  simp_rw [scaled_weight,h.frozen i hi]
  simpa using (rescale_limit ha).const_mul ((L i:ℝ)+1)

theorem TailProfile.weight_grows (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    {i} (hi : i ∉ B) : Tendsto (fun t => weight (s t) i) atTop atTop := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (h.grows i hi)
  simp_rw [scaled_weight]
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [ht.eventually (eventually_ge_atTop (2*M)),ha.eventually (eventually_ge_atTop (r+3))] with t hg hm
  change 2*M ≤ (extraction (s t) i:ℝ) at hg
  exact le_trans (by linarith only [hg] : M ≤ ((extraction (s t) i:ℝ)+1)*(1/2))
    (mul_le_mul_of_nonneg_left (half_le_rescale _ hm) (by positivity))

end
end Foulkes.FixedScale.LargeBox
