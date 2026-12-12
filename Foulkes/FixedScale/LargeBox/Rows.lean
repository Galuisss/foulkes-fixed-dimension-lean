import Foulkes.FixedScale.LargeBox.Prefactor

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology
noncomputable section
variable {r n d : ℕ} {x : Configuration r} {A ε : ℝ}

/-- A fixed relative separation of distinct row positions. -/
def RowGaps (x : Configuration r) (ε : ℝ) : Prop :=
  ∀ i j, i < j → ε*((x.rows i:ℝ)+1) ≤ (x.rows i:ℝ) - x.rows j

namespace Saddle
variable (z : Saddle x n d) {i j : Fin (r+3)}

theorem length_antitone : Antitone z.length :=
  fun _ _ h => add_le_add le_rfl (div_le_div_of_nonneg_right (weight_sorted x h) z.n_pos.le)

theorem odds_antitone : Antitone z.odds := by
  intro i j hij
  have hn := z.n_pos
  have hw := weight_sorted x (Fin.succ_le_succ_iff.mpr hij)
  rw [odds,odds,div_le_div_iff₀ (add_pos (weight_pos _ _) hn) (add_pos (weight_pos _ _) hn)]
  linarith only [mul_le_mul_of_nonneg_right hw hn.le]

theorem phaseStep_mono (hij : i < j) : z.phaseStep i ≤ z.phaseStep j := by
  cases i using Fin.cases with
  | zero => exact z.phaseStep_nonneg _
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
    | succ j =>
      have hu : z.sizes j.succ ≤ z.sizes i.succ := mul_le_mul
        (z.length_antitone hij.le) (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (z.odds_antitone (Fin.succ_le_succ_iff.mp hij.le)) z.n_pos.le))
        (sqrt_nonneg _) (z.length_pos _).le
      exact inv_anti₀ (z.sizes_pos _) hu

theorem mass_time_length (j : Fin (r+2)) :
    z.massScale j.succ*z.length j.succ = weight x j.succ := by
  change (n:ℝ)*z.odds j*z.span j = _
  rw [mul_comm,← mul_assoc,z.span_odds]

theorem variation_gap (h : z.Regular A) (hij : i < j) :
    z.variation i j * (weight x i-weight x j) ≤
      4*edgeConstant r A*weight x i/√(z.massScale j) := by
  have hs : z.length j*z.phaseStep j = (√(z.massScale j))⁻¹ := by
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
    | succ j =>
      change z.span j * (z.span j * √(z.massScale j.succ))⁻¹ = _
      rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (z.span_pos j).ne',one_mul]
  have ht := z.phaseStep_mono hij
  have hg := z.gap_pos h hij
  have he := exp_le_exp.mpr (z.data.2.1 hij.le)
  have hu : z.variation i j * (1-z.quotientRadius i j) ≤ 4*z.phaseStep j := by
    have hgap : z.gap i j = exp (z.v i) * (1-z.quotientRadius i j) := z.gap_eq _ _
    rw [variation,div_mul_eq_mul_div,div_le_iff₀ hg,hgap]
    have ht' := mul_le_mul_of_nonneg_left ht (exp_pos (z.v i)).le
    have hq := mul_le_mul_of_nonneg_right he (z.phaseStep_nonneg j)
    have hp := sub_nonneg.mpr (z.quotient_le hij)
    linarith only [mul_le_mul_of_nonneg_right ht' hp,mul_le_mul_of_nonneg_right hq hp]
  rw [z.edge_identity hij,← mul_assoc]
  refine (mul_le_mul hu (z.edge_upper h hij)
    ((weight_pos x i).le.trans (z.edge_ge_load hij))
    (mul_nonneg (by norm_num) (z.phaseStep_nonneg j))).trans_eq ?_
  rw [div_eq_mul_inv,← hs]; ring

theorem variation_row (h : z.Regular A) (ha : r+3 ≤ x.a) (he : 0 < ε)
    (hg : RowGaps x ε) (hij : i < j) :
    z.variation i j ≤ (8*(r+3:ℝ)*edgeConstant r A/ε)/√(z.massScale j) := by
  have hr := hg i j hij
  have ho : offset r j ≤ offset r i := add_le_add_left
    (Nat.cast_le.mpr (Foulkes.Finite.weightStaircase_strictAnti _ hij).le) _
  have hd : ε*((x.rows i:ℝ)+1)/2 ≤ weight x i-weight x j := by
    unfold weight
    rw [← sub_mul,div_eq_mul_one_div]
    exact mul_le_mul (by linarith) (half_le_rescale x ha) (by norm_num) ((by positivity : 0 ≤ ε*((x.rows i:ℝ)+1)).trans (by linarith))
  have hw := z.variation_gap h hij
  have hp := edgeConstant_pos (r:=r) h.one
  have hm := sqrt_pos.mpr (z.massScale_pos j)
  rw [le_div_iff₀ hm,le_div_iff₀ he]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (x.rows i:ℝ)+1)
  linarith only [(le_div_iff₀ hm).mp hw,
    mul_le_mul_of_nonneg_left (weight_le x i) hp.le,
    mul_le_mul_of_nonneg_left hd (mul_nonneg (z.variation_nonneg h hij) hm.le)]

include z in
theorem massScale_lower {L : ℝ} (ha : r+3 ≤ x.a) (hn : 2*L ≤ n)
    (ht : ∀ i, 4*L ≤ (x.rows i:ℝ)) (i : Fin (r+3)) :
    L ≤ z.massScale i := by
  cases i using Fin.cases with
  | zero => exact (show L ≤ (n:ℝ) by linarith)
  | succ i =>
    have hw : 2*L ≤ weight x i.succ := by linarith only [ht i.succ,half_le_weight x ha i.succ]
    change L ≤ (n:ℝ)*(weight x i.succ/(weight x i.succ+n))
    rw [← mul_div_assoc,le_div_iff₀ (add_pos (weight_pos _ _) z.n_pos)]
    linarith only [mul_le_mul_of_nonneg_right hn (weight_pos x i.succ).le,
      mul_le_mul_of_nonneg_right hw z.n_pos.le]
end Saddle

variable {s : CaseSequence r} {N D : ℕ → ℕ} (Z : ∀ t, Saddle (s t) (N t) (D t))

theorem all_growing (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hl : ∀ i, Tendsto (fun t => ((s t).rows i:ℝ)) atTop atTop) : Growing Z := by
  intro i
  apply tendsto_atTop.mpr
  intro b
  let L := max 0 b
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hr : ∀ᶠ t in atTop, ∀ j, 4*L ≤ ((s t).rows j:ℝ) :=
    eventually_all.mpr fun j => (hl j).eventually (eventually_ge_atTop _)
  filter_upwards [ha.eventually (eventually_ge_atTop (r+3)),ht.eventually (eventually_ge_atTop (2*L)),
    hr] with t h₁ h₂ h₃
  exact (le_max_right 0 b).trans ((Z t).massScale_lower h₁
    ((show 2*L ≤ (s t).a from h₂).trans (Nat.cast_le.mpr (Z t).hn)) h₃ i)

theorem separated_of_rows (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z)
    (he : 0 < ε) (hrow : ∀ᶠ t in atTop, RowGaps (s t) ε) : Separated Z := by
  intro i j hij
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x:=8*(r+3:ℝ)*Saddle.edgeConstant r A/ε)).div_atTop
      (Real.tendsto_sqrt_atTop.comp (hg j)))
  filter_upwards [ha.eventually (eventually_ge_atTop (r+3)),h,hrow] with t ht h₁ h₂
  rw [Real.norm_eq_abs,abs_of_nonneg ((Z t).variation_nonneg h₁ hij)]
  exact (Z t).variation_row h₁ ht he h₂ hij

end
end Foulkes.FixedScale.LargeBox
