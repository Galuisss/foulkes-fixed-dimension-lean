import Foulkes.Transition.EmptyLocal.MixedWeyl

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Topology Equiv Spatial Spatial.Sample Walls
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ} {s : ℕ → Sample r} {ν : ℕ → Fin (r+2) → ℝ}

def ReferenceNear (s : ℕ → Sample r) (ν : ℕ → Fin (r+2) → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ i, |ν t i-(s t).z.v i| ≤ ε*slack (s t).z.v i

theorem ReferenceNear.radius_ratio (hNear : ReferenceNear s ν) (i : Fin (r+2)) :
    Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1) := by
  have hZ : Tendsto (fun t => ν t i-(s t).z.v i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hNear (ε/2) (half_pos hε)] with t ht
    rw [Real.dist_eq,sub_zero]
    exact (ht i).trans_lt ((mul_le_of_le_one_right (half_pos hε).le
      (sub_le_self 1 (exp_pos _).le : slack (s t).z.v i ≤ 1)).trans_lt (half_lt_self hε))
  simpa only [exp_zero] using hZ.rexp

theorem ReferenceNear.slack_bounds (hNear : ReferenceNear s ν) :
    ∀ᶠ t in atTop, (∀ i, ν t i < 0) ∧ ∀ i,
      slack (s t).z.v i ≤ 2*slack (ν t) i ∧ slack (ν t) i ≤ 2*slack (s t).z.v i := by
  filter_upwards [hNear (1/4) (by norm_num)] with t ht
  have hn (i : Fin (r+2)) : ν t i < 0 := by
    have hb := (abs_le.mp (ht i)).2
    have hs : slack (s t).z.v i ≤ -(s t).z.v i := by unfold slack; linarith only [add_one_le_exp ((s t).z.v i)]
    linarith only [hb,hs,(s t).z.neg i]
  refine ⟨hn,fun i => ?_⟩
  have h := LargeBox.exp_error
    (a := (ν t i:ℂ)) (b := ((s t).z.v i:ℂ)) (L := 1)
    (by rw [Complex.norm_exp,Complex.ofReal_re]; exact exp_le_one_iff.mpr (hn i).le)
    (by rw [Complex.norm_exp,Complex.ofReal_re]; exact exp_le_one_iff.mpr ((s t).z.neg i).le)
  simp only [← Complex.ofReal_exp,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_one] at h
  have hb := (abs_le.mp (h.trans (mul_le_mul_of_nonneg_left (ht i) (by norm_num : (0:ℝ) ≤ 2))))
  have hs := slack_pos (s t).z.neg i
  unfold slack at *
  constructor <;> linarith only [hb.1,hb.2,hs]

/-- All sufficiently close mixed walls are contained in the reference clusters. -/
theorem eventually_mixed_swaps (hOdds : OddsLimits s) (hNear : ReferenceNear s ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ᶠ t in atTop, ∀ i j, i < j → dividedGap (ν t) (slack (s t).z.v) (i,j) ≤ δ →
        swap i j ∈ cluster s true := by
  have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), e < 1/2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hSwap,he₀⟩ := (hsmall.and ((hOdds.swaps true).and hpos)).exists
  refine ⟨e/2,half_pos he₀,by linarith only [he],?_⟩
  filter_upwards [hSwap,hNear (e/4) (by positivity)] with t hS hN i j hij hgap
  apply hS i j hij (Or.inl rfl)
  let b := slack (s t).z.v
  have hb := slack_pos (s t).z.neg j
  have hm : b i ≤ b j := (s t).slack_mono hij.le
  change (ν t i-ν t j)/b j ≤ e/2 at hgap
  change ((s t).z.v i-(s t).z.v j)/b j ≤ e
  apply (div_le_iff₀ hb).mpr
  have h1 := (abs_le.mp (hN i)).1
  have h2 := (abs_le.mp (hN j)).2
  linarith only [h1,h2,(div_le_iff₀ hb).mp hgap,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ e/4 by positivity)]

/-- The orbit disks with bounded radius stay within the unit disk at the
actual mixed saddle, using only the reference widths. -/
theorem eventually_mixed_disk_inclusion (hNear : ReferenceNear s ν) :
    ∀ᶠ t in atTop, ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1/4 → ∀ (v : Phases r) (σ : cluster s true),
      disk (ν t ∘ σ.val) (slack (s t).z.v ∘ σ.val) (δ/(1+‖v‖^2)) ⊆
        disk (ν t) (slack (s t).z.v) 1 := by
  have hAlign := eventually_all.mpr fun σ : cluster s true => eventually_all.mpr fun i =>
    ((σ.property.2 i).near (by norm_num : (0:ℝ)<1/8)).and (σ.property.2 i).compare
  filter_upwards [hNear (1/8) (by norm_num),hAlign] with t hn ha δ hδ hδ' v σ p hp i
  have hh := hp i
  simp only [Function.comp_apply] at hh
  have hb := (ha σ i).2.1
  have hq := (div_le_self hδ (le_add_of_nonneg_right (sq_nonneg ‖v‖))).trans hδ'
  have hDiff : |ν t (σ.val i)-ν t i| ≤ (1/2)*slack (s t).z.v i := by
    have h1 := hn (σ.val i)
    have h2 := (ha σ i).1
    have h3 := hn i
    have he := abs_add_le (ν t (σ.val i)-(s t).z.v (σ.val i))
      ((s t).z.v (σ.val i)-(s t).z.v i)
    have hf := abs_add_le (ν t (σ.val i)-(s t).z.v (σ.val i) +
      ((s t).z.v (σ.val i)-(s t).z.v i)) ((s t).z.v i-ν t i)
    rw [abs_sub_comm ((s t).z.v i) (ν t i)] at hf
    have ht : ν t (σ.val i)-ν t i = ν t (σ.val i)-(s t).z.v (σ.val i) +
        ((s t).z.v (σ.val i)-(s t).z.v i) + ((s t).z.v i-ν t i) := by ring
    rw [ht]
    linarith only [h1,h2,h3,he,hf,hb]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((ν t (σ.val i):ℝ):ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,one_mul]
  linarith only [hDiff,hh,mul_le_mul_of_nonneg_right hq (slack_pos (s t).z.neg (σ.val i)).le,
    mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/4)]

/-- The distinguished spatial head does not move under a cluster permutation
when its reference width is separated from every color width. -/
theorem cluster_fixes_zero_of_separation
    (hSep : ∀ᶠ t in atTop, ∀ i ≠ 0, 3*width (s t).z.v i ≤ width (s t).z.v 0)
    (σ : cluster s true) : σ.val 0 = 0 := by
  by_contra hn
  obtain ⟨t,hS,hA⟩ := (hSep.and (σ.property.2 0).compare).exists
  have hi := slack_pos (s t).z.neg 0
  have hj := slack_pos (s t).z.neg (σ.val 0)
  have hW : width (s t).z.v 0 ≤ 2*width (s t).z.v (σ.val 0) := by
    change (slack (s t).z.v 0)⁻¹ ≤ 2*(slack (s t).z.v (σ.val 0))⁻¹
    rw [← one_div,← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀ hi hj,one_mul]
    linarith only [hA.1]
  linarith only [hS _ hn,hW,(s t).z.width_pos (σ.val 0)]

end
end Foulkes.FixedScale.Transition.EmptyLocal
