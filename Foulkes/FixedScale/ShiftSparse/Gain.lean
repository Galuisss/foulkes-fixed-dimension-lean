import Foulkes.FixedScale.ShiftSparse.Scale

namespace Foulkes.FixedScale.ShiftSparse

open Finset Real Foulkes.Finite Parts Spatial

noncomputable section

/-- Select the second tail row if at least half its length is free.
Otherwise choose a row with the maximal available horizontal slack. -/
theorem exists_gain_row {r : ℕ} {μ σ : Fin (r+2) → ℕ} {k : ℕ}
    (h : Horizontal μ σ k) :
    ∃ i : Fin (r+2), min (μ 1/2) (k/(r+2)) ≤ μ i-σ i ∧
      (i = 1 ∨ μ 1 ≤ 2*σ 1) := by
  by_cases h₁ : μ 1 ≤ 2*σ 1
  · obtain ⟨i,hi⟩ := exists_row_slack h
    exact ⟨i,(min_le_right _ _).trans (Nat.div_le_of_le_mul hi),Or.inr h₁⟩
  · exact ⟨1,(min_le_left _ _).trans (by omega),Or.inl rfl⟩

private theorem width_le_of_scale {r d : ℕ} {u M R : ℝ} {w : Fin (r+2) → ℝ} (z : Saddle d w u)
    (hs : Scale w R) (hw : 2^(r+3) < w 0) (hu : -M ≤ u) (i : Fin (r+2)) :
    width z.v i ≤ 1+(Saddle.lowerConstant r M*2^(r+2))*(w i/R) := by
  rw [add_comm (1:ℝ),← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ hs.pos]
  have h₁ := mul_le_mul_of_nonneg_left (z.scale_le hs) (sub_nonneg.mpr (width_ge z.neg i))
  have h₂ := mul_le_mul_of_nonneg_right (z.lower hw hu i) (by positivity : (0:ℝ) ≤ 2^(r+2))
  linarith only [h₁,h₂]

theorem width_head_bounds {r d : ℕ} {u M R : ℝ} {w : Fin (r+2) → ℝ} (z : Saddle d w u)
    (hs : Scale w R) (ha : Antitone w) (hw : 2^(r+3) < w 0) (hu : -M ≤ u) :
    w 0/R/(2*Saddle.volumeConstant r M) ≤ width z.v 0 ∧
      ∀ i, width z.v i ≤ (1+Saddle.lowerConstant r M*2^(r+2))*(w 0/R) := by
  have hw₁ : 1 ≤ w 0 := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hw.le
  have hA := hs.head_ratio_ge_one ha hw₁
  have hV := z.volume_le hs hw hu
  have hV₀ : 0 < Saddle.volumeConstant r M := by
    unfold Saddle.volumeConstant
    exact pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (Saddle.lowerConstant_pos _ _).le) _
  refine ⟨?_,fun i ↦ ?_⟩
  · rw [div_div,div_le_iff₀ (mul_pos hs.pos (mul_pos (by norm_num) hV₀))]
    have hp := width_ge z.neg 0
    have ht := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2*width z.v 0 by linarith only [hp])
    have he := mul_le_mul_of_nonneg_right (show 2*(width z.v 0-1) ≤ 2*width z.v 0 by ring_nf; norm_num) z.volume_pos.le
    linarith only [z.upper 0,ht,he]
  · have ht := width_anti z.neg (z.strict.antitone (Fin.zero_le i))
    have he := width_le_of_scale z hs hw hu 0
    exact ht.trans (he.trans (by nlinarith only [hA]))

/-- The selected row gains both at the head-width and the volume-over-width
scale. The second-row case uses the first two factors of the scale product. -/
theorem gain_row_le {r d : ℕ} {u M R c C v : ℝ} {w : Fin (r+2) → ℝ} {i : Fin (r+2)}
    (z : Saddle d w u) (hs : Scale w R) (ha : Antitone w) (hw : 2^(r+3) < w 0)
    (hw₁ : 0 ≤ w 1) (hu : -M ≤ u) (hc : 0 < c) (hC : 1 ≤ C)
    (hv : c*R ≤ v) (hi : i=1 ∨ w 0 ≤ C*w 1) :
    c * max (w 0/R) (R/(w 0/R)) ≤
      C*(1+Saddle.lowerConstant r M*2^(r+2)) * (v*(-z.v i)) := by
  let A := w 0/R
  let D := 1+Saddle.lowerConstant r M*2^(r+2)
  let g := v*(-z.v i)
  have hw₀ : 1 ≤ w 0 := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hw.le
  have hA : 1 ≤ A := hs.head_ratio_ge_one ha hw₀
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hD : 0 < D := by unfold D; have := Saddle.lowerConstant_pos r M; positivity
  have hv₀ : 0 ≤ v := (mul_pos hc hs.pos).le.trans hv
  have hg : 0 ≤ g := mul_nonneg hv₀ (neg_nonneg.mpr (z.neg i).le)
  have hRA : 1 ≤ R/A := by
    rw [le_div_iff₀ hA₀,one_mul]
    exact (div_le_iff₀ hs.pos).mpr (by simpa only [pow_two] using hs.square 0)
  have hstand : c*R ≤ g*width z.v i := by
    refine hv.trans ?_
    unfold g
    rw [mul_assoc]
    exact le_mul_of_one_le_right hv₀ (width_lower z.neg i)
  have hW := (width_head_bounds z hs ha hw hu).2 i
  have hrest : c*(R/A) ≤ D*g := by
    rw [← mul_div_assoc,div_le_iff₀ hA₀]
    exact hstand.trans ((mul_le_mul_of_nonneg_left hW hg).trans_eq (by ring))
  have hrest' : c*(R/A) ≤ C*D*g := hrest.trans (by
    rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hD.le hg) hC)
  have hhead : c*A ≤ C*D*g := by
    rcases hi with rfl|hi
    · have hFA : w 1/R ≤ R/A := (le_div_iff₀ hA₀).mpr (by
        rw [mul_comm]; exact hs.first_two hw₁)
      have hD₀ : 0 ≤ Saddle.lowerConstant r M*2^(r+2) := by
        have := Saddle.lowerConstant_pos r M
        positivity
      have hW₁ : width z.v 1 ≤ D*(R/A) := (width_le_of_scale z hs hw hu 1).trans (by
        unfold D
        linarith only [hRA,mul_le_mul_of_nonneg_left hFA hD₀])
      have h' : c*R ≤ g*(D*(R/A)) := hstand.trans (mul_le_mul_of_nonneg_left hW₁ hg)
      have h'' : c*A ≤ D*g := by
        rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hA₀] at h'
        apply le_of_mul_le_mul_right _ hs.pos
        linarith only [h']
      exact h''.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hD.le hg) hC)
    · have hFA : A ≤ C*(w 1/R) := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hi hs.pos.le
      have hF := (mul_le_mul_of_nonneg_right hFA hA₀.le).trans
        (show (C*(w 1/R))*A ≤ C*R by
          rw [mul_assoc,mul_comm (w 1/R) A]
          exact mul_le_mul_of_nonneg_left (hs.first_two hw₁) (zero_le_one.trans hC))
      have h' : A ≤ C*(R/A) := by
        rw [← mul_div_assoc,le_div_iff₀ hA₀]
        exact hF
      calc
        _ ≤ c*(C*(R/A)) := mul_le_mul_of_nonneg_left h' hc.le
        _ = C*(c*(R/A)) := by ring
        _ ≤ C*(D*g) := mul_le_mul_of_nonneg_left hrest (zero_le_one.trans hC)
        _ = _ := by ring
  simpa only [A,D,g,mul_max_of_nonneg _ _ hc.le] using max_le hhead hrest'

end
end Foulkes.FixedScale.ShiftSparse
