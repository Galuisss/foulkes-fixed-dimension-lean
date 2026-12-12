import Foulkes.Transition.EmptyCountPole
import Foulkes.Transition.CountVarianceWindow

namespace Foulkes.FixedScale.Transition.EmptyEndpoints

open Finset Real Set Spatial Foulkes.Finite
open scoped Classical

noncomputable section

/-- The exact Weyl extraction weight after specializing the first letter. -/
def endpointWeights {r : ℕ} (q : Configuration r) (i : Fin (r+2)) : ℝ :=
  (q.rows i.succ + weightStaircase (r+2) i : ℕ)

/-- Real endpoint action of the interpolated count curve. -/
def endpointAction {r : ℕ} (n d : ℕ) (W w : Fin (r+2) → ℝ) (s : ℝ) :=
  let ξ := axisCountDeriv (w 0) d n s
  axisLogReal (w 0) d n s - s*ξ + positiveCountPressure d (fun i ↦ exp (w i)) ξ - ∑ i, W i*w i

def weylConstant (r : ℕ) : ℝ := 2^((r+2)+(r+2)^2)

private theorem tailWeylBound_le {r : ℕ} {y : Fin (r+2) → ℝ} (hy : ∀ i, 0 ≤ y i) (h₁ : ∀ i, y i ≤ 1) :
    tailWeylBound y ≤ weylConstant r := by
  let k := r+2
  have hu : (∏ i : Fin k, (1+y i)) ≤ (2:ℝ)^k := by
    refine (prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one (hy i)) (g:=fun _ ↦ 2) (fun i _ ↦ ?_)).trans_eq ?_
    · linarith only [h₁ i]
    · simp only [prod_const,card_univ,Fintype.card_fin,k]
  have hlocal (i : Fin k) : (∏ j ∈ Ioi i, (y i+y j)) ≤ (2:ℝ)^k := by
    refine (prod_le_prod₀ (fun j _ ↦ add_nonneg (hy i) (hy j)) (g:=fun _ ↦ 2) (fun j _ ↦ ?_)).trans ?_
    · linarith only [h₁ i,h₁ j]
    · rw [prod_const]
      exact pow_le_pow_right₀ (by norm_num) (by simpa only [Fintype.card_fin] using card_le_univ (Ioi i))
  have hv : (∏ i : Fin k, ∏ j ∈ Ioi i, (y i+y j)) ≤ (2:ℝ)^(k^2) := by
    refine (prod_le_prod₀ (fun i _ ↦ prod_nonneg (fun j _ ↦ add_nonneg (hy i) (hy j)))
      (g:=fun _ ↦ (2:ℝ)^k) (fun i _ ↦ hlocal i)).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,pow_two]
  unfold tailWeylBound weylConstant
  rw [pow_add]
  exact mul_le_mul hu hv (prod_nonneg (fun i _ ↦ prod_nonneg (fun j _ ↦ add_nonneg (hy i) (hy j)))) (by positivity)

def tiltFraction (κ : ℝ) := min (1/4) (κ/16)

theorem tiltFraction_pos {κ : ℝ} (hκ : 0 < κ) : 0 < tiltFraction κ := lt_min (by norm_num) (by positivity)

private theorem exp_tiltFraction_le {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    exp (tiltFraction κ*δ) ≤ 1+δ/2 := by
  let τ := tiltFraction κ*δ
  have ht₀ : 0 < τ := mul_pos (tiltFraction_pos hκ) hδ
  have ht₁ : τ ≤ δ/4 := (mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) (κ/16)) hδ.le).trans_eq (by ring)
  have ht₂ : τ ≤ 1/4 := ht₁.trans (by linarith only [hδ'])
  have he : exp τ ≤ (1-τ)⁻¹ := by
    have h := inv_anti₀ (show 0 < 1-τ by linarith only [ht₂])
      (show 1-τ ≤ exp (-τ) by linarith only [add_one_le_exp (-τ)])
    simpa only [exp_neg,inv_inv] using h
  refine he.trans ?_
  rw [← one_div,div_le_iff₀ (show 0 < 1-τ by linarith only [ht₂])]
  have h := mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ 1+δ/2 by positivity)
  nlinarith only [hδ',hδ,ht₀,ht₁,ht₂,h, mul_nonneg hδ.le (sub_nonneg.mpr hδ')]

/-- At an actual stationary endpoint the omitted term is suppressed
exponentially in `a` times the positive-color pole gap. -/
theorem remainder_le_exp_saving {r : ℕ} (q : Configuration r) (n d J : ℕ)
    (W w : Fin (r+2) → ℝ) (s : ℝ) (hw : ∀ i, w i < 0) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hColor : ∀ i : Fin (r+1), δ ≤ 1-exp (w i.succ))
    (hn : q.a ≤ n) (hs₀ : 0 ≤ s) (hs₁ : s ≤ q.a)
    (hshift : ∀ i, endpointWeights q i ≤ W i) {κ : ℝ} (hκ : 0 < κ) (hMargin : κ*q.a ≤ (J:ℝ)+1-s)
    (hStat : positiveCountMean d (fun i ↦ exp (w i)) (axisCountDeriv (w 0) d n s) = s) :
    |CountCurve.remainder q n d J| ≤ (n:ℝ)*weylConstant r *
      exp (endpointAction n d W w s - (tiltFraction κ*κ/2)*(q.a:ℝ)*δ) := by
  let y (i : Fin (r+2)) := exp (w i)
  let ξ := axisCountDeriv (w 0) d n s
  let τ := tiltFraction κ*δ
  let V := (4*exp τ/δ)*s
  have hs : s < (n:ℝ)+1 := by
    have hN : (q.a:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hs₁,hN]
  have hξ : ξ ≤ 0 := axisCountDeriv_nonpos (hw 0) d n hs
  have hτ : 0 < τ := mul_pos (tiltFraction_pos hκ) hδ
  have hV : 0 ≤ V := mul_nonneg (div_nonneg (by positivity) hδ.le) hs₀
  have htilt : exp τ ≤ 1+δ/2 := exp_tiltFraction_le hκ hδ hδ₁
  have hbase (a : PositiveAlphabet r d) : exp ξ*positiveWeight y a ≤ 1-δ := by
    obtain ⟨i,hi⟩ := a.property
    refine le_trans (b:=exp (w i.succ)) ?_ (by linarith only [hColor i])
    change exp ξ*positiveWeight (fun i ↦ exp (w i)) a ≤ _
    rw [← exp_positiveSpatialLog,← exp_add]
    apply exp_le_exp.mpr
    rw [positiveSpatialLog_apply,← sum_erase_add _ _ (mem_univ i.succ)]
    have hrest : (∑ j ∈ univ.erase i.succ, (a.val.2.val j:ℝ)*w j) ≤ 0 :=
      sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hw j).le
    have hi' : (1:ℝ) ≤ a.val.2.val i.succ := by exact_mod_cast hi
    have hc := mul_le_mul_of_nonpos_right hi' (hw i.succ).le
    linarith only [hrest,hc,hξ]
  have hInterval (t : ℝ) (ht : t ∈ Icc ξ (ξ+τ)) :
      (∀ a : PositiveAlphabet r d, exp t*positiveWeight y a < 1) ∧ positiveCountVariance d y t ≤ V := by
    have ht' : (t-ξ)/τ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) hτ.le,
      (div_le_iff₀ hτ).mpr (by linarith only [ht.2])⟩
    have h := positiveCountVariance_le_center_mean y (fun _ ↦ (exp_pos _).le) (ξ:=ξ) (τ:=τ) hδ
      (by simpa only [abs_of_nonneg hτ.le] using htilt) hbase ht'
    rw [show ξ+τ*((t-ξ)/τ) = t by field_simp [hτ.ne']; ring,abs_of_nonneg hτ.le,hStat] at h
    exact h
  have he := remainder_stationary_countTail_bound (n:=n) (d:=d) (J:=J) q y (fun _ ↦ (exp_pos _).le)
    (hw 0) rfl hs hτ.le hV hStat (fun t ht ↦ (hInterval t ht).1) (fun t ht ↦ (hInterval t ht).2)
  have hW := tailWeylBound_le (fun i ↦ (exp_pos _).le) (fun i ↦ exp_le_one_iff.mpr (hw i).le)
  let L := ∑ i, endpointWeights q i*w i
  have hL : (∏ i, y i^(q.rows i.succ+weightStaircase (r+2) i)) = exp L := by
    simp only [y,L,exp_sum,endpointWeights,exp_nat_mul]
  rw [hL] at he
  have hτ₂ : τ^2*V ≤ τ*(κ/2)*(q.a:ℝ) := by
    have hη : tiltFraction κ ≤ κ/16 := min_le_right _ _
    have hx : 4*exp τ*tiltFraction κ ≤ κ/2 := by
      have hExp : exp τ ≤ 2 := by linarith only [htilt,hδ₁]
      have hh := mul_le_mul hExp hη (tiltFraction_pos hκ).le (by norm_num : (0:ℝ) ≤ 2)
      linarith only [hh]
    unfold V τ
    have hE : (tiltFraction κ*δ)^2 * (4*exp τ/δ*s) = (tiltFraction κ*δ)*(4*exp τ*tiltFraction κ)*s := by
      field_simp [hδ.ne']
    rw [hE]
    simpa only [mul_assoc,τ] using mul_le_mul_of_nonneg_left
      (mul_le_mul hx hs₁ hs₀ (half_pos hκ).le) hτ.le
  have hGain : -τ*((J:ℝ)+1-s)+τ^2*V ≤ -(tiltFraction κ*κ/2)*(q.a:ℝ)*δ := by
    have hh := mul_le_mul_of_nonneg_left hMargin hτ.le
    calc
      _ ≤ -τ*(κ*(q.a:ℝ))+τ*(κ/2)*(q.a:ℝ) := add_le_add (by linarith only [hh]) hτ₂
      _ = _ := by unfold τ; ring
  have hSpaces : (∑ i, W i*w i) ≤ L :=
    sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_right (hshift i) (hw i).le
  have hN : ((n-J:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n J
  apply le_of_mul_le_mul_right _ (exp_pos L)
  refine he.trans ?_
  have hExp : axisLogReal (w 0) d n s - s*ξ + positiveCountPressure d y ξ - τ*((J:ℝ)+1-s)+τ^2*V ≤
      endpointAction n d W w s -(tiltFraction κ*κ/2)*(q.a:ℝ)*δ+L := by
    unfold endpointAction
    linarith only [hGain,hSpaces]
  have hExp₀ := mul_le_mul hN (exp_le_exp.mpr hExp) (exp_pos _).le (Nat.cast_nonneg _)
  have hW₀ : 0 ≤ tailWeylBound y := by
    unfold tailWeylBound
    exact mul_nonneg (prod_nonneg (fun i _ ↦ add_nonneg zero_le_one (exp_pos _).le))
      (prod_nonneg (fun i _ ↦ prod_nonneg (fun j _ ↦ add_nonneg (exp_pos _).le (exp_pos _).le)))
  refine (mul_le_mul hExp₀ hW hW₀ (by positivity)).trans_eq ?_
  rw [exp_add]
  ring

end
end Foulkes.FixedScale.Transition.EmptyEndpoints
