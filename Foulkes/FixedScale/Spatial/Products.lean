import Foulkes.FixedScale.Spatial.Factors

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}
open Walls
namespace Sample
variable (x : Sample r) {φ χ : Fin (r+2) → ℝ} {p : Fin (r+2) → ℂ} {H ε : ℝ}

def reference (joint : Bool) := ∏ e ∈ edges r joint,x.span e.1 e.2
theorem reference_pos (joint : Bool) : 0 < x.reference joint :=
  prod_pos fun _ _ => x.span_pos _ _

theorem prod_unitEdge (joint : Bool) (φ : Fin (r+2) → ℝ) (p : Fin (r+2) → ℂ) :
    ∏ e ∈ edges r joint,x.unitEdge φ p e =
      inversionWeyl joint (leg φ p) / (x.reference joint:ℂ) := by
  simp only [unitEdge,reference,Complex.ofReal_prod,prod_div_distrib,edges_prod]

theorem edge_error (joint : Bool) (hp : p ∈ disk x.z.v (slack x.z.v) 1)
    (hH : 1 ≤ H) (hφ : x.Inside H φ) (hχ : x.Inside H χ)
    (hε : 0 ≤ ε) (hm : ∀ i, |φ i-χ i| ≤ ε*H*slack x.z.v i) :
    ‖inversionWeyl joint (leg φ p) - inversionWeyl joint (leg χ p)‖ ≤
      (edges r joint).card*ε*(legCost*H)^(edges r joint).card*x.reference joint := by
  have he := prod_error (edges r joint) (x.unitEdge φ p) (x.unitEdge χ p)
    (mul_nonneg (zero_le_one.trans legCost_ge) (zero_le_one.trans hH)) hε
    (x.unitEdge_bound hp hH hφ) (x.unitEdge_bound hp hH hχ) (x.unitEdge_move hp hH hε hm)
  rwa [prod_unitEdge,prod_unitEdge,← sub_div,norm_div,Complex.norm_real,norm_eq_abs,
    abs_of_pos (x.reference_pos _),div_le_iff₀ (x.reference_pos _)] at he

theorem single_bound (hp : p ∈ disk x.z.v (slack x.z.v) 1)
    (hH : 1 ≤ H) (hφ : x.Inside H φ) (i) :
    ‖1-leg φ p i‖ ≤ legCost*H*slack x.z.v i := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (exp (x.z.v i):ℂ) _).trans ?_
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,
    abs_of_pos (sub_pos.mpr (exp_lt_one_iff.mpr (x.z.neg i))),norm_sub_rev,legCost]
  have hs := slack_pos x.z.neg i
  have ht : x.span i i ≤ slack x.z.v i :=
    mul_le_of_le_one_left hs.le (exp_le_one_iff.mpr (x.z.neg i).le)
  have he := mul_nonneg (exp_pos 1).le (zero_le_one.trans hH)
  change slack x.z.v i + _ ≤ _
  linarith only [x.leg_bound hp hH hφ i,mul_le_mul_of_nonneg_left ht he,
    mul_le_mul_of_nonneg_right hH hs.le,mul_nonneg he hs.le]

theorem singletons_bound (joint : Bool) (hp : p ∈ disk x.z.v (slack x.z.v) 1)
    (hH : 1 ≤ H) (hφ : x.Inside H φ) :
    ‖inversionSingletons joint (leg φ p)‖ ≤
      (legCost*H)^(r+2) * inversionSingletons joint x.inversionRadius := by
  cases joint
  · simp only [inversionSingletons,Bool.false_eq_true,ite_false,norm_one,mul_one]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le legCost_ge hH)
  simp only [inversionSingletons,ite_true,norm_prod]
  simpa only [mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,slack,inversionRadius] using
    prod_le_prod₀ (s:=univ) (fun i _ => norm_nonneg _) (fun i _ => x.single_bound hp hH hφ i)

def stepsize (B : Finset (Fin (r+2))) :=
  ∑ i ∈ Bᶜ, 1/√(x.z.mass i)

theorem stepsize_nonneg (B : Finset (Fin (r+2))) : 0 ≤ x.stepsize B :=
  sum_nonneg fun _ _ => by positivity

def kept (B : Finset (Fin (r+2))) (φ : Fin (r+2) → ℝ) := blank Bᶜ φ

theorem Inside.kept {x : Sample r} (h : x.Inside H φ) (B : Finset (Fin (r+2))) :
    x.Inside H (Sample.kept B φ) := by
  intro i
  by_cases hi : i ∈ Bᶜ
  · simpa only [Sample.kept,blank,hi,ite_true,abs_zero] using (abs_nonneg _).trans (h i)
  simpa only [Sample.kept,blank,hi,ite_false] using h i

theorem phase_step (joint : Bool) (v : Phases r) (i) :
    |x.phi joint v i| = |v i.succ| * (1/√(x.z.mass i))*slack x.z.v i := by
  have ht := x.z.angle_eval joint v i
  rw [← phi] at ht
  have hw : 0 < slack x.z.v i := slack_pos x.z.neg i
  have he : x.phi joint v i = (v i.succ/√(x.z.mass i))*slack x.z.v i := by
    rw [← ht,mul_comm (width _ _),mul_assoc,
      show width x.z.v i*slack x.z.v i=1 from inv_mul_cancel₀ hw.ne',mul_one]
  rw [he,abs_mul,abs_div,abs_of_pos hw,abs_of_nonneg (sqrt_nonneg _),one_div,div_eq_mul_inv]

theorem phase_le (v : Phases r) (i) : |v i| ≤ 1+‖v‖^2 := by
  have ht := norm_le_pi_norm v i
  rw [Real.norm_eq_abs] at ht
  nlinarith [sq_nonneg (‖v‖-1)]

theorem phase_move (joint : Bool) (v : Phases r) (B : Finset (Fin (r+2))) (i) :
    |x.phi joint v i-kept B (x.phi joint v) i| ≤ x.stepsize B*(1+‖v‖^2)*slack x.z.v i := by
  by_cases hi : i ∈ Bᶜ
  · rw [kept,blank,ite_eq_left hi,sub_zero,phase_step,mul_comm (x.stepsize _)]
    refine mul_le_mul_of_nonneg_right ?_ (slack_pos x.z.neg _).le
    exact mul_le_mul (phase_le _ _) (single_le_sum (f:=fun i => 1/√(x.z.mass i))
      (fun _ _ => by positivity) hi) (by positivity) (by positivity)
  rw [kept,blank,ite_eq_right hi,sub_self,abs_zero]
  exact mul_nonneg (mul_nonneg (x.stepsize_nonneg _) (by positivity)) (slack_pos x.z.neg _).le

end Sample

theorem Profile.stepsize_zero (h : Profile s B L) (hr : Regime s M) :
    Tendsto (fun t => (s t).stepsize B) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,Sample.stepsize,sum_const_zero] using tendsto_finsetSum Bᶜ fun i hi =>
    (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_sqrt_atTop.comp (h.mass_grows hr (mem_compl.mp hi)))

theorem Profile.inside (h : Profile s B L) (hr : Regime s M) (joint : Bool) :
    ∀ᶠ t in atTop, ∀ v, (s t).Inside (1+‖v‖^2) ((s t).phi joint v) := by
  have ht (i) : ∀ᶠ t in atTop, 1/√((s t).z.mass i) ≤ 2 := by
    by_cases hi : i ∈ B
    · have hh := (tendsto_const_nhds (x:=(1:ℝ))).div (h.mass_limit hr hi).sqrt (by positivity)
      apply hh.eventually (ge_mem_nhds _)
      have hg : 1 ≤ √((L i:ℝ)+1) := one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
      exact (one_div_le_one_div_of_le zero_lt_one hg).trans_lt (by norm_num)
    exact ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_sqrt_atTop.comp (h.mass_grows hr hi))).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [eventually_all.mpr ht] with t ht v i
  rw [Sample.phase_step,mul_comm 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Sample.phase_le _ _) (ht i)
    (by positivity) (by positivity)) (slack_pos (s t).z.neg _).le

end
end Foulkes.FixedScale.Spatial
