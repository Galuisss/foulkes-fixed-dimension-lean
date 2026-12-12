import Foulkes.Transition.CountMedium
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

namespace Foulkes.FixedScale.Transition

open Finset Real Set Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem weight_le_pow_sum (q : ι → ℝ) {c : ℝ} (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, q i ≤ c) (f : ι → ℕ) :
    colorWeight q f ≤ c^(∑ i, f i) := by
  rw [colorWeight,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => pow_nonneg (hq i) _) (fun i _ => pow_le_pow_left₀ (hq i) (hq' i) _)

private theorem pos_sum_of_color_mem {d : ℕ} {f : ι → ℕ} (hf : f ∈ colorShell ι d) :
    0 < ∑ i, f i := by
  have hf₀ := (mem_colorShell f d).mp hf |>.1
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by by_contra! h; exact hf₀ (funext h)
  exact (Nat.pos_of_ne_zero hi).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- Uniform geometric bound for the omitted color terms. -/
def mediumTail (σ : ℝ) (ι : Type*) [Fintype ι] (e : ℕ) : ℝ :=
    (σ^e/(1-σ^2))*((1-σ)⁻¹ ^ Fintype.card ι-1)

/-- Truncating the color alphabet has a uniform exponentially small cost
as long as the medium letter radii stay bounded away from one. -/
theorem mediumColorLog_increment_bound {σ z : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ σ^2)
    {e d : ℕ} (hed : e ≤ d) :
    0 ≤ mediumColorLog z q d-mediumColorLog z q e ∧
      mediumColorLog z q d-mediumColorLog z q e ≤ mediumTail σ ι e := by
  have hσ₂ : σ^2 < 1 := pow_lt_one₀ hσ hσ' (by decide)
  have hS : colorShell ι e ⊆ colorShell ι d := by
    intro f hf
    obtain ⟨hf0,hfd⟩ := (mem_colorShell f e).mp hf
    exact (mem_colorShell f d).mpr ⟨hf0,hfd.trans hed⟩
  have hsummand f (hf : f ∈ colorShell ι d) :
      0 ≤ z*colorWeight q f ∧ z*colorWeight q f ≤ σ^2 := by
    have hw := colorWeight_nonneg q hq f
    have hpow := pow_le_pow_of_le_one (sq_nonneg σ) hσ₂.le (Nat.one_le_of_lt (pos_sum_of_color_mem hf))
    exact ⟨mul_nonneg hz hw,(mul_le_of_le_one_left hw hz').trans
      ((weight_le_pow_sum q hq hq' f).trans (by simpa only [pow_one] using hpow))⟩
  have hdiff : mediumColorLog z q d-mediumColorLog z q e =
      ∑ f ∈ colorShell ι d \ colorShell ι e, -log (1-z*colorWeight q f) := by
    unfold mediumColorLog
    exact (eq_sub_iff_add_eq.mpr (sum_sdiff hS)).symm
  rw [hdiff]
  constructor
  · apply sum_nonneg
    intro f hf
    obtain ⟨hw,hw'⟩ := hsummand f (mem_sdiff.mp hf).1
    exact neg_nonneg.mpr (log_nonpos (sub_pos.mpr (hw'.trans_lt hσ₂)).le (sub_le_self _ hw))
  · let C := σ^e/(1-σ^2)
    have hC : 0 ≤ C := div_nonneg (pow_nonneg hσ _) (sub_pos.mpr hσ₂).le
    calc
      _ ≤ ∑ f ∈ colorShell ι d \ colorShell ι e, C*colorWeight (fun _ => σ) f := by
        apply sum_le_sum
        intro f hf
        obtain ⟨hfD,hfE⟩ := mem_sdiff.mp hf
        obtain ⟨hw,hw'⟩ := hsummand f hfD
        have hfe : e ≤ ∑ i, f i := le_of_not_ge fun h =>
          hfE ((mem_colorShell f e).mpr ⟨(mem_colorShell f d |>.mp hfD).1,h⟩)
        have hqf : z*colorWeight q f ≤ σ^e*colorWeight (fun _ => σ) f := by
          rw [show colorWeight (fun _ : ι => σ) f = σ^(∑ i, f i) by rw [colorWeight,prod_pow_eq_pow_sum]]
          refine (mul_le_of_le_one_left (colorWeight_nonneg q hq f) hz').trans
            ((weight_le_pow_sum q hq hq' f).trans ?_)
          rw [← pow_mul, Nat.mul_comm 2, pow_mul,pow_two]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hσ hσ'.le hfe) (pow_nonneg hσ _)
        have h := (log_one_sub_difference hw (hw'.trans_lt hσ₂)).2
        simp only [sub_zero,log_one,zero_sub] at h
        refine h.trans ((div_le_div_of_nonneg_left hw (sub_pos.mpr hσ₂)
          (sub_le_sub_left hw' _)).trans ?_)
        change _ ≤ σ^e/(1-σ^2)*_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hqf (sub_pos.mpr hσ₂).le
      _ ≤ _ := by
        rw [← mul_sum]
        have hs := sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=colorShell ι d)
          (t:=colorShell ι e)) (fun f _ _ => colorWeight_nonneg (fun _ : ι => σ) (fun _ => hσ) f)
        have hb := colorWeight_partial_sum_bound (fun _ : ι => σ) (fun _ => hσ) (fun _ => hσ') d
        rw [prod_const,card_univ] at hb
        exact mul_le_mul_of_nonneg_left (hs.trans hb) hC

/-- Limiting logarithm of the Euler constant in the medium letters. -/
def mediumColorLimit (q : ι → ℝ) : ℝ :=
  ⨆ d : ℕ, mediumColorLog 1 q d

private theorem bounded_mediumColorLog {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ σ^2) :
    BddAbove (Set.range (mediumColorLog 1 q)) := by
  refine ⟨mediumTail σ ι 0,?_⟩
  rintro _ ⟨d,rfl⟩
  have h := (mediumColorLog_increment_bound hσ hσ' zero_le_one le_rfl q hq hq' (Nat.zero_le d)).2
  have hS : colorShell ι 0 = ∅ := by
    ext f
    have hn : f ∉ colorShell ι 0 := fun hf =>
      (pos_sum_of_color_mem hf).not_ge (mem_colorShell f 0 |>.mp hf).2
    simp [hn]
  simpa [mediumColorLog,hS] using h

theorem tendsto_mediumColorLimit {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ σ^2) :
    Tendsto (mediumColorLog 1 q) atTop (𝓝 (mediumColorLimit q)) := by
  refine tendsto_atTop_ciSup (fun e d hed => ?_) (bounded_mediumColorLog hσ hσ' q hq hq')
  exact sub_nonneg.mp (mediumColorLog_increment_bound hσ hσ' zero_le_one le_rfl q hq hq' hed).1

/-- The positive-color logarithm converges with varying letter radii
and varying degree cuts, uniformly up to the unit count radius. -/
theorem tendsto_mediumColorLog_varying {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ σ^2)
    (Q : ℕ → ι → ℝ) (z : ℕ → ℝ) (d : ℕ → ℕ)
    (hqLim : ∀ i, Tendsto (fun n => Q n i) atTop (𝓝 (q i)))
    (hzLim : Tendsto z atTop (𝓝 1)) (hd : Tendsto d atTop atTop)
    (hQ : ∀ᶠ n in atTop, (∀ i, 0 ≤ Q n i) ∧ (∀ i, Q n i ≤ σ^2))
    (hz : ∀ᶠ n in atTop, 0 ≤ z n ∧ z n ≤ 1) :
    Tendsto (fun n => mediumColorLog (z n) (Q n) (d n)) atTop (𝓝 (mediumColorLimit q)) := by
  have hconst := tendsto_mediumColorLimit hσ hσ' q hq hq'
  have htail : Tendsto (mediumTail σ ι) atTop (𝓝 0) := by
    unfold mediumTail
    simpa only [zero_div,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ hσ').div_const (1-σ^2)).mul_const
        ((1-σ)⁻¹ ^ Fintype.card ι-1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := htail.eventually_lt_const (show 0 < ε/3 by positivity)
  have hc := Metric.tendsto_nhds.mp hconst (ε/3) (by positivity)
  obtain ⟨E,hE₀,hE₁⟩ := (ht.and hc).exists
  have hprefix : Tendsto (fun n => mediumColorLog (z n) (Q n) E) atTop
      (𝓝 (mediumColorLog 1 q E)) := by
    unfold mediumColorLog
    refine tendsto_finsetSum _ (fun f hf => ?_)
    have hwQ : Tendsto (fun n => colorWeight (Q n) f) atTop (𝓝 (colorWeight q f)) :=
      tendsto_finsetProd _ (fun i _ => (hqLim i).pow (f i))
    have hqw : colorWeight q f < 1 :=
      (weight_le_pow_sum q hq hq' f).trans_lt
        (pow_lt_one₀ (sq_nonneg σ) (pow_lt_one₀ hσ hσ' (by decide)) (pos_sum_of_color_mem hf).ne')
    have harg : Tendsto (fun n => 1-z n*colorWeight (Q n) f) atTop (𝓝 (1-colorWeight q f)) := by
      simpa only [one_mul] using (hzLim.mul hwQ).const_sub 1
    have hL := (continuousAt_log (sub_pos.mpr hqw).ne').tendsto.comp harg
    simpa only [one_mul,Function.comp_apply] using hL.neg
  have hpre := Metric.tendsto_nhds.mp hprefix (ε/3) (by positivity)
  filter_upwards [hQ,hz,hpre,(tendsto_atTop.mp hd E)] with n hQn hzn hpn hdn
  have hGap := mediumColorLog_increment_bound hσ hσ' hzn.1 hzn.2 (Q n) hQn.1 hQn.2 hdn
  rw [Real.dist_eq,abs_lt] at hE₁ hpn ⊢
  exact ⟨by linarith only [hE₁.1,hpn.1,hGap.1,hε],by linarith only [hE₁.2,hpn.2,hGap.2,hE₀]⟩

/-- With a single long coordinate, the positive-color count times the
coordinate spacing converges to the logarithm of the medium Euler constant. -/
theorem tendsto_spaced_mediumColorMean {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ σ^2)
    (Q : ℕ → ι → ℝ) (x z : ℕ → ℝ) (d : ℕ → ℕ)
    (hqLim : ∀ i, Tendsto (fun n => Q n i) atTop (𝓝 (q i)))
    (hxLim : Tendsto x atTop (𝓝 1)) (hzLim : Tendsto z atTop (𝓝 1))
    (hd : Tendsto d atTop atTop) (hxPow : Tendsto (fun n => x n^d n) atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, 0 < x n ∧ x n < 1)
    (hQ : ∀ᶠ n in atTop, (∀ i, 0 ≤ Q n i) ∧ (∀ i, Q n i ≤ σ^2*x n))
    (hz : ∀ᶠ n in atTop, 0 ≤ z n ∧ z n ≤ 1) :
    Tendsto (fun n => (-log (x n))*mediumColorMean (x n) (z n) (Q n) (d n)) atTop
      (𝓝 (mediumColorLimit q)) := by
  let ρ := σ^2
  let C := (1-ρ)⁻¹ ^ Fintype.card ι - 1
  have hρ : 0 ≤ ρ := sq_nonneg _
  have hρ' : ρ < 1 := pow_lt_one₀ hσ hσ' (by decide)
  have hinv : 1 ≤ (1-ρ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hρ'),one_mul]
    linarith
  have hC : 0 ≤ C := sub_nonneg.mpr (one_le_pow₀ hinv)
  have hprod (u : ι → ℝ) (hu : ∀ i, u i ≤ ρ) :
      (∏ i, (1-u i)⁻¹)-1 ≤ C := by
    apply sub_le_sub_right _ 1
    rw [← card_univ,← prod_const]
    exact prod_le_prod₀ (fun i _ => inv_nonneg.mpr (sub_pos.mpr ((hu i).trans_lt hρ')).le)
      (fun i _ => inv_anti₀ (sub_pos.mpr hρ') (sub_le_sub_left (hu i) 1))
  have hQ' : ∀ᶠ n in atTop, (∀ i, 0 ≤ Q n i) ∧ (∀ i, Q n i ≤ ρ) := by
    filter_upwards [hx,hQ] with n hx hQ
    exact ⟨hQ.1,fun i => (hQ.2 i).trans (mul_le_of_le_one_right hρ hx.2.le)⟩
  have hL := tendsto_mediumColorLog_varying hσ hσ' q hq hq' Q z d hqLim hzLim hd hQ' hz
  have ht₀ : Tendsto (fun n => x n^d n/(1-ρ)*C) atTop (𝓝 0) := by
    simpa only [zero_div,zero_mul] using (hxPow.div_const (1-ρ)).mul_const C
  have hlog : Tendsto (fun n => -log (x n)) atTop (𝓝 0) := by
    change Tendsto (fun n => -(log ∘ x) n) atTop (𝓝 0)
    simpa only [log_one,neg_zero] using ((continuousAt_log one_ne_zero).tendsto.comp hxLim).neg
  have ht₁ : Tendsto (fun n => (-log (x n))/(1-ρ)*C) atTop (𝓝 0) := by
    simpa only [zero_div,zero_mul] using (hlog.div_const (1-ρ)).mul_const C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g:=fun n => mediumColorLog (z n) (Q n) (d n)-x n^d n/(1-ρ)*C)
    (h:=fun n => mediumColorLog (z n) (Q n) (d n)+(-log (x n))/(1-ρ)*C)
  · simpa only [sub_zero] using hL.sub ht₀
  · simpa only [add_zero] using hL.add ht₁
  · filter_upwards [hx,hz,hQ] with n hxn hzn hQn
    have hb := (mediumColorMean_bounds hxn.1 hxn.2 hzn.1 hzn.2 hρ hρ' (Q n) hQn.1 hQn.2 (d n)).1
    have hp := hprod (fun i => Q n i/x n) (fun i => (div_le_iff₀ hxn.1).mpr (hQn.2 i))
    have hden : 0 < 1-ρ := sub_pos.mpr hρ'
    have hm : z n * x n^d n/(1-ρ) ≤ x n^d n/(1-ρ) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg hxn.1.le _) hzn.2) hden.le
    have he := mul_le_mul hp hm (div_nonneg (mul_nonneg hzn.1 (pow_nonneg hxn.1.le _)) hden.le) hC
    exact (sub_le_sub_left (by simpa only [mul_comm] using he) _).trans hb
  · filter_upwards [hx,hz,hQ,hQ'] with n hxn hzn hQn hQn'
    have hb := (mediumColorMean_bounds hxn.1 hxn.2 hzn.1 hzn.2 hρ hρ' (Q n) hQn.1 hQn.2 (d n)).2
    have hp := hprod (Q n) hQn'.2
    have hden : 0 < 1-ρ := sub_pos.mpr hρ'
    have hl : 0 ≤ -log (x n) := neg_nonneg.mpr (log_neg hxn.1 hxn.2).le
    have hm : (-log (x n))*z n/(1-ρ) ≤ (-log (x n))/(1-ρ) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hl hzn.2) hden.le
    have he := mul_le_mul hp hm (div_nonneg (mul_nonneg hl hzn.1) hden.le) hC
    exact hb.trans (add_le_add_right (by simpa only [mul_comm] using he) _)

/-- Any positive medium letter gives a strict separation of the Euler
constant in the count equation from the shell comparison constant. -/
theorem exp_mediumColorLimit_gt {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) (hq' : ∀ i, q i ≤ σ^2) (i₀ : ι) :
    (∏ i, (1-q i)⁻¹) < exp (mediumColorLimit q) := by
  have hu : σ^2 < 1 := pow_lt_one₀ hσ hσ' (by decide)
  have he := mediumColorLog_exp_gap q (z:=1) zero_lt_one le_rfl hu hq hq' i₀ (show 2 ≤ 2 by rfl)
  simp only [one_mul] at he
  have hpos : 0 < ∏ i, (1-q i)⁻¹ :=
    prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr ((hq' i).trans_lt hu))
  have hfactor : 1 < (1-q i₀^2)⁻¹ := by
    rw [inv_eq_one_div,lt_div_iff₀ (sub_pos.mpr (pow_lt_one₀ (hq i₀).le
      ((hq' i₀).trans_lt hu) (by decide))),one_mul]
    nlinarith only [hq i₀]
  exact ((lt_mul_of_one_lt_right hpos hfactor).trans_le he).trans_le
    (exp_le_exp.mpr (le_ciSup (bounded_mediumColorLog hσ hσ' q (fun i => (hq i).le) hq') 2))

end
end Foulkes.FixedScale.Transition
