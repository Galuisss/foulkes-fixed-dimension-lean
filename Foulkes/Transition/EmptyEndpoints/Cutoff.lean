import Foulkes.Transition.EmptyEndpoints.Certificate

namespace Foulkes.FixedScale.Transition.EmptyEndpoints

open Finset Filter Topology Real Set Spatial

noncomputable section

private theorem positiveCountMean_le_zero {r d : ℕ} (w : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) {ξ : ℝ} (hξ : ξ ≤ 0) :
    positiveCountMean d (fun i ↦ exp (w i)) ξ ≤ positiveCountMean d (fun i ↦ exp (w i)) 0 := by
  unfold positiveCountMean
  apply sum_le_sum
  intro a _
  have hW : 0 ≤ positiveWeight (fun i ↦ exp (w i)) a := prod_nonneg fun i _ ↦ pow_nonneg (exp_pos _).le _
  have hW' : positiveWeight (fun i ↦ exp (w i)) a < 1 := by
    rw [← exp_positiveSpatialLog]
    apply exp_lt_one_iff.mpr
    obtain ⟨i,hi⟩ := a.property
    rw [positiveSpatialLog_apply]
    exact sum_neg' (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hw j).le)
      ⟨i.succ,mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast hi) (hw _)⟩
  simp only [exp_zero,one_mul]
  have hh := mul_le_of_le_one_left hW (exp_le_one_iff.mpr hξ)
  exact div_le_div₀ hW hh (sub_pos.mpr hW') (sub_le_sub_left hh _)

/-- The stationary mixed mean is no greater than the zero-tilt mean. -/
theorem stationary_count_le_zero_mean {r : ℕ} (q : Configuration r)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0) {t s : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hs : s < (q.a:ℝ)+1)
    (hStat : interpolatedCountMean q.a q.b (fun i ↦ exp (w i)) t
      (interpolatedCountTilt q.a q.b (w 0) t s) = s) :
    s ≤ interpolatedCountMean q.a q.b (fun i ↦ exp (w i)) t 0 := by
  have hsb : s < (q.b:ℝ)+1 := hs.trans_le (add_le_add (Nat.cast_le.mpr q.a_le_b) le_rfl)
  have hξ : interpolatedCountTilt q.a q.b (w 0) t s ≤ 0 := by
    unfold interpolatedCountTilt
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (axisCountDeriv_nonpos (hw 0) _ _ hsb))
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (axisCountDeriv_nonpos (hw 0) _ _ hs))
  rw [← hStat]
  unfold interpolatedCountMean
  exact add_le_add (mul_le_mul_of_nonneg_left (positiveCountMean_le_zero w hw hξ) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (positiveCountMean_le_zero w hw hξ) ht.1)

/-- The usual floor cutoff supplies the linear margin once the
zero-tilt positive count stays below `(1 - 2κ) a`. -/
theorem mixedEndpointData_of_cutoff {r : ℕ} (q : Configuration r)
    (W ref : Fin (r+2) → ℝ) (w : ℝ → Fin (r+2) → ℝ) (s : ℝ → ℝ)
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hW : ∀ i, endpointWeights q i ≤ W i)
    (hw : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, w t i < 0)
    (hClose : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin (r+1), w t i.succ ≤ inflate ref i.succ)
    (hCount : ∀ t ∈ Set.Icc (0:ℝ) 1, s t ∈ Set.Icc (0:ℝ) ((⌊(1-κ)*(q.a:ℝ)⌋₊:ℕ):ℝ))
    (hMean : ∀ t ∈ Set.Icc (0:ℝ) 1, interpolatedCountMean q.a q.b (fun i ↦ exp (w t i)) t 0 ≤ (1-2*κ)*(q.a:ℝ))
    (hStat : ∀ t ∈ Set.Icc (0:ℝ) 1, interpolatedCountMean q.a q.b (fun i ↦ exp (w t i)) t
      (interpolatedCountTilt q.a q.b (w t 0) t (s t)) = s t) :
    MixedEndpointData q ⌊(1-κ)*(q.a:ℝ)⌋₊ W ref w s κ := by
  let J := ⌊(1-κ)*(q.a:ℝ)⌋₊
  have hJ : (J:ℝ) ≤ q.a := (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hκ₁) q.a_pos.le)).trans
    (mul_le_of_le_one_left q.a_pos.le (sub_le_self _ hκ.le))
  refine ⟨hW,hw,hClose,fun t ht ↦ ⟨(hCount t ht).1,(hCount t ht).2.trans hJ⟩,fun t ht ↦ ?_,hStat⟩
  have hs := ((hCount t ht).2.trans hJ).trans_lt (lt_add_one _)
  have he := (stationary_count_le_zero_mean q (w t) (hw t ht) ht hs (hStat t ht)).trans (hMean t ht)
  have hj := Nat.lt_floor_add_one ((1-κ)*(q.a:ℝ))
  nlinarith only [he,hj]

end
end Foulkes.FixedScale.Transition.EmptyEndpoints
