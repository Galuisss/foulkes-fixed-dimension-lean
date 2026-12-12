import Foulkes.FixedScale.Spatial.LocalLimit
import Foulkes.FixedScale.Spatial.Adaptive

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}

open Equiv Walls

def Sample.odds (x : Sample r) (i : Fin (r+2)) := exp (x.z.v i)/slack x.z.v i

theorem Sample.odds_pos (x : Sample r) (i) : 0 < x.odds i :=
  div_pos (exp_pos _) (slack_pos x.z.neg i)

theorem Sample.slack_mono (x : Sample r) : Monotone (slack x.z.v) :=
  fun _ _ hij => sub_le_sub_left (exp_le_exp.mpr (x.z.strict.antitone hij)) _

theorem Sample.odds_anti (x : Sample r) : Antitone x.odds :=
  fun _ _ hij => div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (x.z.strict.antitone hij))
    (slack_pos x.z.neg _) (x.slack_mono hij)

theorem Sample.odds_gap (x : Sample r) (i j) :
    1-x.odds j/x.odds i = (exp (x.z.v i)-exp (x.z.v j))/(exp (x.z.v i)*slack x.z.v j) := by
  have hi := slack_pos x.z.neg i
  have hj := slack_pos x.z.neg j
  unfold odds
  field_simp
  unfold slack;ring

theorem Sample.log_gap (x : Sample r) (i j) :
    1-x.odds j/x.odds i ≤ dividedGap x.z.v (slack x.z.v) (i,j) := by
  rw [x.odds_gap,dividedGap,← div_div]
  apply div_le_div_of_nonneg_right _ (slack_pos x.z.neg j).le
  rw [div_le_iff₀ (exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (x.z.v j-x.z.v i)) (exp_pos (x.z.v i)).le
  rw [← exp_add,add_sub_cancel] at ht
  linarith only [ht]

def Aligned (s : ℕ → Sample r) (i j : Fin (r+2)) : Prop :=
  Tendsto (fun t => (s t).odds j/(s t).odds i) atTop (𝓝 1)

theorem Aligned.refl (s : ℕ → Sample r) (i) : Aligned s i i := by
  simp only [Aligned,div_self (Sample.odds_pos _ _).ne']
  exact tendsto_const_nhds

theorem Aligned.symm (h : Aligned s i j) : Aligned s j i := by
  unfold Aligned at *
  simpa only [inv_div,inv_one] using h.inv₀ one_ne_zero

theorem Aligned.trans {k} (h : Aligned s i j) (h' : Aligned s j k) : Aligned s i k := by
  unfold Aligned at *
  simpa only [one_mul,div_mul_div_cancel₀ (Sample.odds_pos _ _).ne'] using h'.mul h

def cluster (s : ℕ → Sample r) (joint : Bool) : Subgroup (Perm (Fin (r+2))) where
  carrier := {σ | (joint = true ∨ σ 0 = 0) ∧ ∀ i, Aligned s i (σ i)}
  one_mem' := ⟨Or.inr rfl,fun i => Aligned.refl s i⟩
  mul_mem' := by
    intro σ τ hσ hτ
    refine ⟨?_,fun i => (hτ.2 i).trans (hσ.2 (τ i))⟩
    exact or_iff_not_imp_left.mpr fun hj => by
      rw [Perm.mul_apply,hτ.1.resolve_left hj,hσ.1.resolve_left hj]
  inv_mem' := by
    intro σ hσ
    exact ⟨hσ.1.imp_right (fun h => σ.symm_apply_eq.mpr h.symm),
      fun i => (by simpa using (hσ.2 (σ.symm i)).symm : Aligned s i (σ.symm i))⟩

theorem Aligned.swap (h : Aligned s i j) (hij : i < j) (hi : joint = true ∨ i ≠ 0) :
    Equiv.swap i j ∈ cluster s joint := by
  refine ⟨hi.imp_right (fun hn => swap_apply_of_ne_of_ne (Ne.symm hn)
    (ne_of_lt ((Fin.zero_le _).trans_lt hij))),fun k => ?_⟩
  by_cases hi : k=i
  · simpa [hi] using h
  by_cases hj : k=j
  · simpa [hj] using h.symm
  rw [swap_apply_of_ne_of_ne hi hj]
  exact Aligned.refl _ _

def OddsLimits (s : ℕ → Sample r) : Prop :=
  ∀ i j : Fin (r+2), i < j → ∃ x : ℝ,
    Tendsto (fun t => (s t).odds j/(s t).odds i) atTop (𝓝 x) ∧ x ≤ 1

theorem odds_subsequence (s : ℕ → Sample r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ OddsLimits (s ∘ φ) := by
  let f (t : ℕ) (i j : Fin (r+2)) := min 1 ((s t).odds j/(s t).odds i)
  have hp : ∀ᶠ t in atTop, f t ∈ Set.Icc (fun _ _ => (0:ℝ)) (fun _ _ => (1:ℝ)) :=
    Eventually.of_forall fun t => ⟨fun i j => le_min zero_le_one
      (div_nonneg ((s t).odds_pos _).le ((s t).odds_pos _).le),fun i j => min_le_left _ _⟩
  obtain ⟨m,hm,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hp.frequently
  refine ⟨φ,hφ,fun i j hij => ⟨m i j,?_,hm.2 i j⟩⟩
  apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j).congr'
  exact Eventually.of_forall fun t =>
    min_eq_right ((div_le_one ((s (φ t)).odds_pos _)).mpr ((s (φ t)).odds_anti hij.le))

theorem OddsLimits.swaps (h : OddsLimits s) (joint : Bool) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ t in atTop, ∀ i j, i < j → (joint = true ∨ i ≠ 0) →
      dividedGap (s t).z.v (slack (s t).z.v) (i,j) ≤ δ → swap i j ∈ cluster s joint := by
  have he (i j) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ t in atTop, i < j → (joint = true ∨ i ≠ 0) →
      dividedGap (s t).z.v (slack (s t).z.v) (i,j) ≤ δ → swap i j ∈ cluster s joint := by
    by_cases hij : i < j
    · obtain ⟨u,hu,hb⟩ := h i j hij
      by_cases hu' : u = 1
      · subst u
        exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ hi _ =>
          Aligned.swap hu hij hi
      have hl := lt_of_le_of_ne hb hu'
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < (1-u)/2 by linarith))] with δ hd
      filter_upwards [hu.eventually (gt_mem_nhds (show u < (1+u)/2 by linarith))] with t ht
      intro _ _ hh
      exact False.elim (by linarith only [((s t).log_gap i j).trans hh,hd,ht])
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => False.elim (hij h)
  simp_rw [eventually_all]
  intro i j hij hi
  exact (he i j).mono fun δ h => h.mono fun t ht => ht hij hi

theorem Sample.odds_width (x : Sample r) (i) : x.odds i + 1 = width x.z.v i := by
  rw [odds,div_eq_mul_inv]
  exact (congrArg (· + 1) (width_div x.z.neg i)).trans (sub_add_cancel _ _)

theorem Aligned.compare (h : Aligned s i j) :
    ∀ᶠ t in atTop, slack (s t).z.v j ≤ 2*slack (s t).z.v i ∧
      exp ((s t).z.v j) ≤ 4*exp ((s t).z.v i) := by
  filter_upwards [h.symm.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2)),
    h.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2))] with t ht hu
  have ha := (div_le_iff₀ ((s t).odds_pos j)).mp ht
  have hb := (div_le_iff₀ ((s t).odds_pos i)).mp hu
  have hw : width (s t).z.v i ≤ 2*width (s t).z.v j := by
    rw [← Sample.odds_width,← Sample.odds_width]
    linarith only [ha]
  have hi := slack_pos (s t).z.neg i
  have hj := slack_pos (s t).z.neg j
  have hs : slack (s t).z.v j ≤ 2*slack (s t).z.v i := by
    change (slack (s t).z.v i)⁻¹ ≤ 2*(slack (s t).z.v j)⁻¹ at hw
    field_simp at hw
    simpa only [mul_comm (slack _ i)] using hw
  refine ⟨hs,?_⟩
  have he := mul_le_mul hb hs hj.le (mul_nonneg (by norm_num) ((s t).odds_pos _).le)
  rw [mul_mul_mul_comm,Sample.odds,Sample.odds,div_mul_cancel₀ _ hj.ne',
    div_mul_cancel₀ _ hi.ne'] at he
  norm_num at he
  exact he

theorem Aligned.near (h : Aligned s i j) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in atTop, |(s t).z.v j-(s t).z.v i| ≤ δ*slack (s t).z.v i := by
  filter_upwards [h.compare,h.eventually (ge_mem_nhds (by linarith : (1:ℝ)<1+δ/2)),
    h.symm.eventually (ge_mem_nhds (by linarith : (1:ℝ)<1+δ/2))] with t hc ha hb
  have he := ((le_div_iff₀ (slack_pos (s t).z.neg i)).mp ((s t).log_gap j i))
  have hf := ((le_div_iff₀ (slack_pos (s t).z.neg j)).mp ((s t).log_gap i j))
  have hu := mul_le_mul_of_nonneg_right ha (slack_pos (s t).z.neg j).le
  have hv := mul_le_mul_of_nonneg_right hb (slack_pos (s t).z.neg i).le
  exact abs_le.mpr ⟨by linarith only [he,hv,mul_pos hd (slack_pos (s t).z.neg i)],
    by linarith only [hf,hu,mul_le_mul_of_nonneg_left hc.1 hd.le]⟩

theorem Aligned.radius (h : Aligned s i j) :
    Tendsto (fun t => exp ((s t).z.v j)/exp ((s t).z.v i)) atTop (𝓝 1) := by
  simp_rw [← exp_sub]
  conv => arg 3; rw [← exp_zero]
  apply Tendsto.rexp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.near (half_pos hε)] with t ht
  rw [Real.dist_eq,sub_zero]
  exact ht.trans_lt ((mul_le_of_le_one_right (half_pos hε).le
    (sub_le_self _ (exp_pos _).le : slack (s t).z.v i ≤ 1)).trans_lt (half_lt_self hε))

theorem Profile.fixes (h : Profile s B L) (hr : Regime s M) (σ : cluster s joint)
    (hi : i ∈ B) : σ.val i = i := by
  have ha := σ.property.2 i
  by_cases hj : σ.val i ∈ B
  · have ht := tendsto_nhds_unique (h.radius_ratio hr hi hj) ha.radius
    exact (h.strict hr).injOn hj hi (by
      have he := (div_eq_one_iff_eq (by positivity : (L i:ℝ)+1 ≠ 0)).mp ht
      exact_mod_cast add_right_cancel he)
  exact False.elim (zero_ne_one (tendsto_nhds_unique (h.cross_zero hr hj hi) ha.symm.radius))

end
end Foulkes.FixedScale.Spatial
