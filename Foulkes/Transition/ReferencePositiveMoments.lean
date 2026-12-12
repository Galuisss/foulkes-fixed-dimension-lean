import Foulkes.Transition.ReferenceSecant
import Foulkes.Transition.ReferenceChart
import Foulkes.Transition.ReferenceCountMean

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators Classical
noncomputable section

/-- Positive-color first moments are bounded by the complete
geometric box, row by row. -/
theorem positiveWeight_firstMoment_le {r d : ℕ} (w : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) (k : Fin (r+2)) :
    ∑ α : PositiveAlphabet r d, (α.val.2.val k:ℝ)*positiveWeight (fun i => exp (w i)) α ≤
      exp (w k)*width w k*volume w := by
  let f (i : PositiveAlphabet r d) := ((positiveAlphabetEquivBox r d).symm i).val
  have hf : Function.Injective f := fun i j h => (positiveAlphabetEquivBox r d).symm.injective (Subtype.ext h)
  have fe (i : PositiveAlphabet r d) : (part (f i) k:ℝ)*exp (logAt (f i) 0 w) =
      (i.val.2.val k:ℝ)*positiveWeight (fun j => exp (w j)) i := by
    have he := logAt_exp (f i) 0 w 0
    simp only [Nat.zero_add,pow_one,exp_zero,one_mul] at he
    rw [he]
    rfl
  simp_rw [← fe]
  let g (α : Spatial.Atom (r+2) d) := (part α k:ℝ)*exp (logAt α 0 w)
  change (∑ i, g (f i)) ≤ _
  rw [← sum_image hf.injOn]
  simpa only [Nat.zero_add,pow_one,Nat.cast_zero,zero_add,one_pow,div_one,mul_one] using
    (box_first (univ.image f) (u:=0) le_rfl hw k 0)

/-- The positive spatial curvature on the real chart has the same
row sparsity factor as the reference load. -/
theorem positiveSpatialCurvature_le_of_pole {r d : ℕ} (w : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ i : PositiveAlphabet r d, positiveWeight (fun k => exp (w k)) i ≤ 1-δ)
    (k : Fin (r+2)) :
    positiveSpatialCurvature d w 0 k ≤ (δ^2)⁻¹*(exp (w k)*width w k*volume w) := by
  unfold positiveSpatialCurvature
  calc
    _ ≤ ∑ i : PositiveAlphabet r d, (δ^2)⁻¹*((i.val.2.val k:ℝ)*positiveWeight (fun j => exp (w j)) i) := by
      apply sum_le_sum
      intro i _
      have he : δ ≤ 1-exp (positiveSpatialLog i w) := by
        rw [exp_positiveSpatialLog]
        linarith only [hP i]
      have hcurv : binaryCurvature (positiveSpatialLog i w) ≤ exp (positiveSpatialLog i w)/δ^2 :=
        div_le_div_of_nonneg_left (exp_pos _).le (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le he 2)
      simp only [zero_add,← exp_positiveSpatialLog,div_eq_inv_mul] at hcurv ⊢
      exact (mul_le_mul_of_nonneg_left hcurv (Nat.cast_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (positiveWeight_firstMoment_le (d:=d) w hw k) (by positivity)

/-- The real positive-color count varies by a geometric first moment
times the displacement in width-normalized coordinates. -/
theorem abs_positiveCountMean_referenceChart_sub_le {r d : ℕ} (b v : Fin (r+2) → ℝ)
    (hb : ∀ i, b i < 0) (hs : Antitone b) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hv : ‖v‖ ≤ ρ) :
    let δ := 1-exp (b (Fin.succ 0)/2)
    |positiveCountMean d (fun k => exp (referenceChart b v k)) 0-
      positiveCountMean d (fun k => exp (b k)) 0| ≤
      ρ*(δ^2)⁻¹*((r+2:ℝ)*(2*exp 1*2^(r+2))*volume b) := by
  dsimp only
  let w := referenceChart b v
  let b' := inflate b
  let δ := 1-exp (b (Fin.succ 0)/2)
  have hδ : 0 < δ := sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (hb _) (by norm_num)))
  have hba : Antitone (fun i : Fin (r+2) => b i/2) := fun i j hij =>
    div_le_div_of_nonneg_right (hs hij) (by norm_num)
  have hbn : ∀ i, b i/2 < 0 := fun i => div_neg_of_neg_of_pos (hb i) (by norm_num)
  have hbr (i : Fin (r+2)) : b' i ≤ b i/2 := by unfold b' inflate; linarith only [slack_le b i]
  have hbar (i : Fin (r+2)) : |v i| ≤ ρ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v i).trans hv
  have hwb (i : Fin (r+2)) : w i ≤ b' i := by
    unfold w b' referenceChart inflate
    have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hbar i).trans hρ')) (slack_pos hb i).le
    change b i+slack b i*v i ≤ b i+slack b i/2
    linarith only [he]
  have hbb (i : Fin (r+2)) : b i ≤ b' i := by unfold b' inflate; have := slack_pos hb i; linarith
  have hlogMono {p q : Fin (r+2) → ℝ} (h : ∀ i, p i ≤ q i) (α : PositiveAlphabet r d) :
      positiveSpatialLog α p ≤ positiveSpatialLog α q := by
    simp only [positiveSpatialLog_apply]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)
  have he (α : PositiveAlphabet r d) :
      |positiveSpatialLog α w-positiveSpatialLog α b| ≤
        ρ*(∑ i, (α.val.2.val i:ℝ)*slack b i) := by
    simp only [positiveSpatialLog_apply,w,referenceChart,slack,mul_add,sum_add_distrib,add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hsl := (slack_pos hb i).le
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (α.val.2.val i:ℝ)),
      abs_of_nonneg (show 0 ≤ 1-exp (b i) from hsl)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbar i) hsl) (Nat.cast_nonneg _)).trans_eq (by unfold slack; ring)
  have hp (α : PositiveAlphabet r d) : exp (positiveSpatialLog α b') ≤ 1-δ := by
    rw [exp_positiveSpatialLog]
    have hx := positiveWeight_le_firstColor (fun i => b i/2) hbn hba (ξ:=0) le_rfl α
    simp only [exp_zero,one_mul] at hx
    refine le_trans ?_ (hx.trans_eq (by unfold δ; ring))
    simp only [← exp_positiveSpatialLog,exp_le_exp]
    exact hlogMono hbr α
  have hsec (α : PositiveAlphabet r d) :
      |binaryDensity (positiveSpatialLog α w)-binaryDensity (positiveSpatialLog α b)| ≤
        (δ^2)⁻¹*exp (positiveSpatialLog α b')*(ρ*(∑ i, (α.val.2.val i:ℝ)*slack b i)) := by
    obtain ⟨q,hq₀,hq₁,hq⟩ := exists_binaryCurvature_secant (positiveSpatialLog_neg b hb α)
      (positiveSpatialLog_neg w (fun i => (hwb i).trans_lt (inflate_neg hb i)) α)
    have hc := binaryCurvature_mono (hq₁.trans (max_le (hlogMono hbb α) (hlogMono hwb α)))
      (positiveSpatialLog_neg b' (inflate_neg hb) α)
    have hc' : binaryCurvature (positiveSpatialLog α b') ≤ (δ^2)⁻¹*exp (positiveSpatialLog α b') := by
      have hd : δ ≤ 1-exp (positiveSpatialLog α b') := by linarith only [hp α]
      simpa only [binaryCurvature,div_eq_inv_mul] using (div_le_div_of_nonneg_left (exp_pos (positiveSpatialLog α b')).le (sq_pos_of_pos hδ)
        (pow_le_pow_left₀ hδ.le hd 2))
    rw [hq,abs_mul,abs_of_nonneg (by unfold binaryCurvature; positivity)]
    exact mul_le_mul (hc.trans hc') (he α) (abs_nonneg _) (by positivity)
  simp only [positiveCountMean,← exp_positiveSpatialLog,exp_zero,one_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have heq (α : PositiveAlphabet r d) := hsec α
  simp only [binaryDensity] at heq
  refine (sum_le_sum (s:=univ) fun α _ => heq α).trans ?_
  rw [show (∑ α : PositiveAlphabet r d, (δ^2)⁻¹*exp (positiveSpatialLog α b') *
      (ρ*∑ i, (α.val.2.val i:ℝ)*slack b i)) =
      ρ*(δ^2)⁻¹*∑ i, slack b i*(∑ α : PositiveAlphabet r d, (α.val.2.val i:ℝ)*exp (positiveSpatialLog α b')) by
    simp only [mul_sum]
    rw [sum_comm (s:=(univ : Finset (PositiveAlphabet r d))) (t:=(univ : Finset (Fin (r+2))))]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro α _
    ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _i : Fin (r+2), (2*exp 1*2^(r+2))*volume b := by
      apply sum_le_sum
      intro i _
      have ha := positiveWeight_firstMoment_le (d:=d) b' (inflate_neg hb) i
      simp only [exp_positiveSpatialLog]
      have hsl : slack b i*width b i = 1 := mul_inv_cancel₀ (slack_pos hb i).ne'
      have h₁ := mul_le_mul (inflate_bound b i) (width_inflate hb i)
        (zero_lt_one.trans_le (width_ge (inflate_neg hb) i)).le (by positivity)
      have h₂ := mul_le_mul h₁ (volume_inflate hb)
        (zero_lt_one.trans_le (volume_ge (inflate_neg hb))).le
        (mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)
          (mul_nonneg (by norm_num) (zero_le_one.trans (width_ge hb i))))
      refine mul_le_mul_of_nonneg_left (ha.trans h₂) (slack_pos hb i).le |>.trans ?_
      rw [show slack b i*((exp 1*exp (b i))*(2*width b i)*((2:ℝ)^(r+2)*volume b)) =
        (slack b i*width b i)*exp (b i)*((2*exp 1*2^(r+2))*volume b) by ring,hsl,one_mul]
      exact mul_le_of_le_one_left (by positivity [show 0 < volume b from zero_lt_one.trans_le (volume_ge hb)])
        (exp_le_one_iff.mpr (hb i).le)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]; ring

end
end Foulkes.FixedScale.Transition
