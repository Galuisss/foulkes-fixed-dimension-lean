import Foulkes.FixedScale.Walls.Estimate
import Foulkes.FixedScale.LargeBox.Rows

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ : ℝ}
    {i j : Fin (r+3)}

theorem gap_relative (h : z.Regular A) (hij : i < j) :
    1-weight x j/weight x i ≤ edgeConstant r A * dividedGap z.v z.inverseLength (i,j) := by
  have hl : 1-z.quotientRadius i j ≤ z.v i-z.v j := by
    unfold quotientRadius; linarith only [add_one_le_exp (z.v j-z.v i)]
  have hu := mul_le_mul hl (z.edge_upper h hij) ((weight_pos x i).le.trans (z.edge_ge_load hij))
    (sub_pos.mpr (z.v_strict h hij)).le
  rw [← z.edge_identity hij] at hu
  rw [← mul_le_mul_iff_left₀ (weight_pos x i),sub_mul,div_mul_cancel₀ _ (weight_pos x i).ne',one_mul]
  simp only [dividedGap,inverseLength,div_inv_eq_mul]
  linarith only [hu]

theorem gap_relative_rev (h : z.Regular A) (hij : i < j) :
    (1-z.quotientRadius i j)*z.length j ≤
      32*A*(1-weight x j/weight x i) := by
  have he := mul_le_mul_of_nonneg_left (z.edge_lower h hij) (sub_nonneg.mpr (z.quotient_le hij))
  apply le_of_mul_le_mul_right _ (weight_pos x i)
  rw [mul_assoc (32*A),sub_mul 1 (weight x j/weight x i),div_mul_cancel₀ _ (weight_pos x i).ne',one_mul,z.edge_identity hij]
  linarith only [he]

theorem near_radius (h : z.Regular A) (hij : i < j)
    (hw : 1/2 ≤ weight x j / weight x i)
    (hg : 32*A*(1-weight x j/weight x i) ≤ 1/2)
    (hd : 32*A*(1-weight x j/weight x i) ≤ δ/8) :
    z.v i-z.v j ≤ δ/2 * z.inverseLength i ∧ z.inverseLength j ≤ 2*z.inverseLength i := by
  have hw' := (le_div_iff₀ (weight_pos x i)).mp hw
  have hh : z.length i ≤ 2*z.length j := by
    unfold length
    have := z.n_pos
    field_simp
    linarith only [hw',this]
  have hb : z.inverseLength j ≤ 2*z.inverseLength i := by
    unfold inverseLength
    have := z.length_pos i
    have := z.length_pos j
    field_simp
    rwa [mul_comm _ (2:ℝ)]
  have ht := z.gap_relative_rev h hij
  have hu : 1-z.quotientRadius i j ≤ 1/2 :=
    (le_mul_of_one_le_right (sub_nonneg.mpr (z.quotient_le hij)) (z.length_ge j)).trans (ht.trans hg)
  have he : (z.v i-z.v j)*z.quotientRadius i j ≤ 1-z.quotientRadius i j := by
    have hk := mul_le_mul_of_nonneg_left (add_one_le_exp (z.v i-z.v j)) (exp_pos (z.v j-z.v i)).le
    rw [← exp_add,sub_add_sub_cancel,sub_self,exp_zero] at hk
    unfold quotientRadius
    linarith only [hk]
  have hk := mul_le_mul_of_nonneg_left (show 1/2 ≤ z.quotientRadius i j by linarith only [hu])
    (sub_pos.mpr (z.v_strict h hij)).le
  have hv : z.v i-z.v j ≤ δ/4*z.inverseLength j := by
    rw [inverseLength,← div_eq_mul_inv,le_div_iff₀ (z.length_pos _)]
    linarith only [ht,hd,mul_le_mul_of_nonneg_right (hk.trans he) (z.length_pos j).le]
  have hδ : 0 ≤ δ := by
    linarith only [hd,ht,mul_nonneg (sub_nonneg.mpr (z.quotient_le hij)) (z.length_pos j).le]
  exact ⟨by linarith only [hv,mul_le_mul_of_nonneg_left hb hδ],hb⟩

end
end Foulkes.FixedScale.LargeBox.Saddle
