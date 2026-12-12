import Foulkes.Transition.CountColorBox
import Foulkes.Transition.CountProfile

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators Classical
noncomputable section

private def positiveInclusion {r a b : ℕ} (h : a ≤ b) :
    PositiveAlphabet r a ↪ PositiveAlphabet r b where
  toFun i := ⟨⟨Fin.castLE (Nat.succ_le_succ h) i.val.1,i.val.2⟩,i.property⟩
  inj' i j hEq := by
    apply Subtype.ext
    have h₀ : i.val.1 = j.val.1 := by
      apply Fin.ext
      exact congrArg (fun k : PositiveAlphabet r b => k.val.1.val) hEq
    refine Sigma.ext h₀ ?_
    exact Sigma.ext_iff.mp (congrArg Subtype.val hEq) |>.2

private theorem positiveInclusion_mem_range {r a b : ℕ} (hab : a ≤ b) (i : PositiveAlphabet r b) :
    i ∈ univ.image (positiveInclusion hab) ↔ (i.val.1.val:ℕ) ≤ a := by
  constructor
  · rintro hi
    obtain ⟨f,_,rfl⟩ := mem_image.mp hi
    exact Nat.le_of_lt_succ f.val.1.isLt
  · intro hi
    refine mem_image.mpr ⟨⟨⟨⟨i.val.1.val,Nat.lt_succ_of_le hi⟩,i.val.2⟩,i.property⟩,mem_univ _,?_⟩
    apply Subtype.ext
    apply Sigma.ext
    · exact Fin.ext rfl
    · rfl

private theorem positiveWeight_sum_le_volume {r d : ℕ} (w : Fin (r+2) → ℝ)
    (hw : ∀ j, w j < 0) (S : Finset (PositiveAlphabet r d)) :
    ∑ i ∈ S, positiveWeight (fun k => exp (w k)) i ≤ volume w := by
  let F (α : Spatial.Atom (r+2) d) := ∏ i, exp (w i)^part α i
  let f (i : PositiveAlphabet r d) := ((positiveAlphabetEquivBox r d).symm i).val
  have hf : Function.Injective f := fun i j h => (positiveAlphabetEquivBox r d).symm.injective (Subtype.ext h)
  have fe (i : PositiveAlphabet r d) : F (f i) = positiveWeight (fun k => exp (w k)) i := rfl
  simp_rw [← fe]
  rw [← sum_image hf.injOn]
  refine (box_sum (S.image f) (fun k j => exp (w k)^j) (fun _ _ => by positivity)).trans ?_
  unfold volume width
  apply prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by positivity)
  intro i _
  have hq : exp (w i) < 1 := exp_lt_one_iff.mpr (hw i)
  rw [← tsum_geometric_of_lt_one (exp_pos _).le hq]
  exact (summable_geometric_of_lt_one (exp_pos _).le hq).sum_le_tsum _ (fun _ _ => by positivity)

/-- The positive-color mean at the wider degree differs from that at
the reference degree by an exponentially small shell, uniformly for
nonpositive count tilt. -/
theorem positiveCountMean_degree_increment_le_of_cap {r a b : ℕ} (hab : a ≤ b) (w : Fin (r+2) → ℝ)
    {c : ℝ} (hc : c < 0) (hcap : ∀ j, w j ≤ c) {ξ : ℝ} (hξ : ξ ≤ 0)
    (hsmall : exp (c*(a:ℝ)) ≤ 1/2) :
    let w' := fun j => w j-c/2
    let D := positiveCountMean b (fun k => exp (w k)) ξ-positiveCountMean a (fun k => exp (w k)) ξ
    0 ≤ D ∧ D ≤ 2*exp (ξ+(c/2)*(a:ℝ))*volume w' := by
  dsimp only
  let q (i : PositiveAlphabet r b) := exp ξ*positiveWeight (fun k => exp (w k)) i
  let f (i : PositiveAlphabet r b) := q i/(1-q i)
  let S := univ.filter fun i : PositiveAlphabet r b => a < i.val.1.val
  let v (j : Fin (r+2)) := w j-c/2
  have hv (i : Fin (r+2)) : v i < 0 := by
    dsimp only [v]
    linarith only [hc,hcap i]
  have hi : (univ.image (positiveInclusion hab)) =
      univ.filter (fun i : PositiveAlphabet r b => i.val.1.val ≤ a) := by
    ext i
    simp only [positiveInclusion_mem_range,mem_filter,mem_univ,true_and]
  have he : positiveCountMean b (fun k => exp (w k)) ξ-positiveCountMean a (fun k => exp (w k)) ξ =
      ∑ i ∈ S, f i := by
    change (∑ i, f i)-(∑ i, f (positiveInclusion hab i)) = _
    rw [← sum_image (positiveInclusion hab).injective.injOn,hi,
      ← sum_filter_add_sum_filter_not (univ : Finset (PositiveAlphabet r b)) (fun i => i.val.1.val ≤ a)]
    simp only [add_sub_cancel_left,S,not_le]
  rw [he]
  have ha (i : PositiveAlphabet r b) (hi : i ∈ S) : (a:ℝ) ≤ ∑ k, (i.val.2.val k:ℝ) := by
    exact_mod_cast ((mem_filter.mp hi).2.le.trans_eq (mem_piAntidiag.mp i.val.2.property).1.symm)
  have hb (i : PositiveAlphabet r b) (hi : i ∈ S) : q i ≤ 1/2 := by
    unfold q
    rw [← exp_positiveSpatialLog,← exp_add]
    refine (exp_le_exp.mpr ?_).trans hsmall
    have H := sum_le_sum (s:=univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hcap j) (Nat.cast_nonneg (i.val.2.val j)))
    rw [← sum_mul] at H
    have h := mul_le_mul_of_nonpos_right (ha i hi) (hc).le
    rw [positiveSpatialLog_apply]
    linarith only [H,h,hξ]
  have hrad (i : PositiveAlphabet r b) (hi : i ∈ S) : q i ≤
      exp (ξ+(c/2)*(a:ℝ))*positiveWeight (fun j => exp (v j)) i := by
    unfold q
    rw [← exp_positiveSpatialLog,← exp_positiveSpatialLog,← exp_add,← exp_add]
    apply exp_le_exp.mpr
    simp only [positiveSpatialLog_apply,v,mul_sub,sum_sub_distrib,← sum_mul]
    have hh := mul_le_mul_of_nonpos_right (ha i hi) (by linarith only [hc] : c/2 ≤ 0)
    linarith only [hh]
  have hq (i : PositiveAlphabet r b) : 0 ≤ q i :=
    mul_nonneg (exp_pos _).le (prod_nonneg fun j _ => by positivity)
  refine ⟨sum_nonneg (fun i hi => div_nonneg (hq i) (by linarith only [hb i hi])),?_⟩
  calc
    _ ≤ ∑ i ∈ S, (2*exp (ξ+(c/2)*(a:ℝ)))*positiveWeight (fun j => exp (v j)) i := by
      apply sum_le_sum
      intro i hi
      have hden : 0 < 1-q i := by linarith only [hb i hi]
      have hD : f i ≤ 2*q i := by
        dsimp only [f]
        rw [div_le_iff₀ hden,mul_assoc,mul_left_comm 2]
        exact le_mul_of_one_le_right (hq i) (by linarith only [hb i hi])
      exact hD.trans ((mul_le_mul_of_nonneg_left (hrad i hi) (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (positiveWeight_sum_le_volume v hv S) (by positivity)


theorem positiveCountMean_degree_increment_le {r a b : ℕ} (hab : a ≤ b) (w : Fin (r+2) → ℝ)
    (hw : ∀ j, w j < 0) (hsort : Antitone w) {ξ : ℝ} (hξ : ξ ≤ 0)
    (hsmall : exp (w 0*(a:ℝ)) ≤ 1/2) :
    let w' := fun j => w j-w 0/2
    let D := positiveCountMean b (fun k => exp (w k)) ξ-positiveCountMean a (fun k => exp (w k)) ξ
    0 ≤ D ∧ D ≤ 2*exp (ξ+(w 0/2)*(a:ℝ))*volume w' :=
  positiveCountMean_degree_increment_le_of_cap hab w (hw 0) (fun j => hsort (Fin.zero_le j)) hξ hsmall

end
end Foulkes.FixedScale.Transition
