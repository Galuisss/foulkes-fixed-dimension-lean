import Foulkes.FixedScale.Spatial.LocalPositive
import Foulkes.FixedScale.Uncapped.LocalInput
import Foulkes.FixedScale.ShiftSparse.Local

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}

open Foulkes.Finite

theorem localCountInput (r : ℕ) : ShiftSparse.LocalCountInput r := by
  intro x ρ s M hx ha hr hc hw hg
  have hd : Tendsto (fun t => (s t).d) atTop atTop :=
    ha.congr' (hx.mono fun _ ht => ht.1.symm)
  have hh : HeadRoom s true := fun _ => eventually_headRoom (fun t => (s t).z) hd
    (headWidth_div_tendsto (fun t => (s t).z) hd hw) _
  have he := inversion_lower hr hc hh (fun h => by cases h) hd hg
  refine ⟨lossDegree r,?_⟩
  filter_upwards [hx,he] with t ht he
  rw [(s t).layer_eq_fourier (x t) (ρ t) ht.1 (congrFun ht.2),← ht.1]
  exact he

theorem Saddle.weight_strict {d : ℕ} {w : Fin (r+2) → ℝ} {u : ℝ} (z : Saddle d w u) :
    StrictAnti w := by
  intro i j hij
  have hd : 2 ≤ d := by have := z.fits;unfold Fits at this;omega
  let σ := Equiv.swap i j
  let S := parts (r+2) d 2
  have hz (a) : (z.v ∘ σ) a < 0 := z.neg _
  have he (α) (hα : α ∈ S) :=
    And.intro (logAt_neg z.count z.neg (nonsingleton _ _ α hα))
      (logAt_neg z.count hz (nonsingleton _ _ α hα))
  have ha := he _ (axis_mem hd i)
  have hh : logAt (axis d i) u z.v ≠ logAt (axis d i) u (z.v ∘ σ) := by
    rw [axis_log,axis_log,Function.comp_apply,show σ i = j by simp [σ]]
    exact fun h => (z.strict hij).ne' (mul_left_cancel₀
      (by positivity : (d:ℝ) ≠ 0) (add_left_cancel h))
  have hp : 0 < energy S u z.v u (z.v ∘ σ) :=
    sum_pos' (fun α hα => divergence_nonneg (he α hα).1 (he α hα).2)
      ⟨_,axis_mem hd i,divergence_pos ha.1 ha.2 hh⟩
  rw [energy_eq,sub_self,zero_mul,zero_add] at hp
  by_contra! hn
  apply hp.not_ge
  apply sum_nonpos
  intro k _
  rw [show load S u (z.v ∘ σ) k = load S u z.v (σ k) from load_relabel _ _,z.eqs,z.eqs,
    Function.comp_apply]
  by_cases hi : k = i
  · rw [hi,show σ i = j by simp [σ]]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (z.strict hij).le) (sub_nonpos.mpr hn)
  by_cases hj : k = j
  · rw [hj,show σ j = i by simp [σ]]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (z.strict hij).le) (sub_nonneg.mpr hn)
  simp [σ,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem Sample.order (x : Sample r) : StrictAnti x.L := by
  intro i j hij
  exact Nat.cast_lt (α:=ℝ) |>.mp (lt_of_add_lt_add_right (x.z.weight_strict hij))

open Uncapped

def extraLabels (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ) : Fin (r+2) → ℕ :=
  Fin.cons (x.second-(j+1)+1) (fun i => η i+weightStaircase (r+1) i)

theorem extra_labels (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ) :
    (fun i => (extraLabels x j η i:ℝ)+1) = extraLoads x j η := by
  funext i
  cases i using Fin.cases <;> simp [extraLabels,extraLoads];ring

def extraSample (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ)
    (z : Saddle x.tailSize (extraLoads x j η) 0) : Sample r where
  d := x.tailSize
  u := 0
  L := extraLabels x j η
  n := 0
  z := ⟨z.v,z.count,z.neg,z.strict,z.fits,fun i => (z.eqs i).trans (congrFun (extra_labels x j η).symm i)⟩

theorem extra_top (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ) (hj : j < x.second) :
    extraLabels x j η 0 ≤ x.tailSize := by
  have hh : x.tailSize = x.second+x.tail := by
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
  rw [extraLabels,Fin.cons_zero,hh]
  omega

theorem extra_degree (s : ℕ → Sample r)
    (hl : ∀ᶠ t in atTop, (s t).L 0 ≤ (s t).d)
    (hh : ∀ i : Fin (r+1), Tendsto (fun t => (s t).w 0/(s t).w i.succ) atTop atTop) :
    ∀ᶠ t in atTop, ∑ i, (s t).L i ≤ 2*(s t).d := by
  have he := eventually_all.mpr fun i => (hh i).eventually_ge_atTop (↑(r+1:ℕ))
  filter_upwards [hl,he] with t ht hu
  have hb : (∑ i : Fin (r+1), (s t).L i.succ) ≤ (s t).L 0 := by
    have hk (i : Fin (r+1)) : (r+1)*(s t).L i.succ ≤ (s t).L 0 := by
      have hm := (le_div_iff₀ ((s t).z.weight_pos i.succ)).mp (hu i)
      unfold Sample.w at hm
      push_cast at hm
      exact_mod_cast (show ((r:ℝ)+1)*((s t).L i.succ:ℝ) ≤ (s t).L 0 by
        nlinarith only [hm,Nat.cast_nonneg (α:=ℝ) r])
    have ha := sum_le_sum (s:=univ) fun i _ => hk i
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ha
    exact Nat.le_of_mul_le_mul_left ha (by omega)
  rw [Fin.sum_univ_succ]
  omega

theorem localLowerInput (r : ℕ) : Uncapped.LocalLowerInput r := by
  intro x j η z hD hRatio _ hOther
  let s := fun t => extraSample (x t) (j t) (η t) (z t)
  have hW (t) : (s t).w = extraLoads (x t) (j t) (η t) := extra_labels _ _ _
  have hh : Tendsto (fun t => (s t).L 0) atTop atTop := by
    simpa only [s,extraSample,extraLabels,Fin.cons_zero] using hD
  have hl : ∀ᶠ t in atTop, (s t).L 0 ≤ (s t).d := by
    filter_upwards [hD.eventually_gt_atTop 1] with t ht
    exact extra_top (x t) (j t) (η t) (by omega)
  have hd := tendsto_atTop_mono' atTop hl hh
  have hr : Regime s 0 := by
    refine ⟨?_,Eventually.of_forall fun t => ?_,Eventually.of_forall fun t => (s t).order⟩
    · exact tendsto_atTop_mono (fun t => le_add_of_nonneg_right zero_le_one)
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hh)
    simp [s,extraSample]
  have hc : CountWindow s false := ⟨by simp,by simp,by simp⟩
  have hw : ∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2 := by
    filter_upwards [hRatio.eventually (ge_mem_nhds zero_lt_one),hd.eventually_gt_atTop 0] with t ht hd
    rw [hW]
    exact (div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr hd))).mp ht
  have he := inversion_lower hr hc (by simp [HeadRoom]) (fun _ => Eventually.of_forall fun _ => rfl)
    hd hw
  have hb := extra_degree s hl (fun i => by simp_rw [hW];exact hOther i)
  refine ⟨_,(lossDegree_pos r).le,?_⟩
  filter_upwards [he,hb] with t he hb
  rw [(s t).shiftTerm_eq_fourier (x t) _ (η t) rfl rfl rfl hb]
  simp only [objective,mul_neg,sum_neg_distrib,← sub_eq_add_neg,Bool.false_eq_true,ite_false,
    sub_zero,hW] at he
  simp only [extraExponent,mul_comm ((z t).v _)]
  exact he

end
end Foulkes.FixedScale.Spatial
