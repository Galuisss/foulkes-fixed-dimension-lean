import Foulkes.Transition.EmptyStationaryExistence
import Foulkes.Transition.ReferenceSecantMatrix
import Foulkes.Transition.ReferenceChart

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators
noncomputable section

private theorem norm_sq_le_sum_sq {k : ℕ} (g : Fin k → ℝ) : ‖g‖^2 ≤ ∑ i, (g i)^2 := by
  have htot : 0 ≤ ∑ i, (g i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have hn : ‖g‖ ≤ √(∑ i, (g i)^2) :=
    (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs]
      apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
      rw [sq_abs,sq_sqrt htot]
      exact single_le_sum (s:=univ) (f:=fun i => (g i)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (sq_sqrt htot)

/-- Uniform relative error in the actual spatial loads, together with
strict feasibility in the count equation, gives an exact mixed saddle
on the width-normalized chart of the non-singleton reference. -/
theorem exists_emptyCountStationary_of_reference {r : ℕ} (x : Configuration r)
    {L : Fin (r+2) → ℝ} (z : Spatial.Saddle x.a L 0) (hL : 2^(r+3) < L 0)
    {t J ρ ε : ℝ} (ht : t ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hJa : J ≤ x.a)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (hε : 0 ≤ ε)
    (hsmall : referenceSecantInverseCost r * ((r+3:ℝ)*ε) < ρ)
    (hcount : ∀ v : Fin (r+2) → ℝ, ‖v‖ ≤ ρ →
      interpolatedCountMean x.a x.b (fun k => exp (referenceChart z.v v k)) t 0 < J)
    (herror : ∀ v : Fin (r+2) → ℝ, ‖v‖ ≤ ρ → ∀ i,
      |profiledSpatialLoad x t J (referenceChart z.v v) i-
        load (parts (r+2) x.a 2) 0 (referenceChart z.v v) i| ≤ ε*L i) :
    ∃ y : EmptyCountStationary x t J L, ∀ i, |(y.w i-z.v i)*width z.v i| < ρ := by
  have hchart (v : Fin (r+2) → ℝ) : emptyStationaryChart z.v (width z.v) v = referenceChart z.v v := by
    funext i
    simp only [emptyStationaryChart,referenceChart,width,div_eq_inv_mul,inv_inv]
  let F := emptyStationaryResidual x t J L z.v (width z.v) L
  let G (v : Fin (r+2) → ℝ) := fun i => (load (parts (r+2) x.a 2) 0 (referenceChart z.v v) i-L i)/L i
  have herr (v : Fin (r+2) → ℝ) (hv : ‖v‖ ≤ ρ) : ‖F v-G v‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro i
    simp only [F,G,Pi.sub_apply,emptyStationaryResidual,hchart,← sub_div,sub_sub_sub_cancel_right,
      Real.norm_eq_abs,abs_div,abs_of_pos (z.weight_pos i)]
    exact (div_le_iff₀ (z.weight_pos i)).mpr (herror v hv i)
  have hRef : G 0 = 0 := by
    funext i
    have h0 : referenceChart z.v 0 = z.v := by ext j; simp [referenceChart]
    simp only [G,h0,z.eqs,sub_self,zero_div,Pi.zero_apply]
  have hF₀ : ‖F 0‖ ≤ ε := by simpa only [hRef,sub_zero] using herr 0 (by simpa only [norm_zero] using hρ.le)
  have hboundary (v : Fin (r+2) → ℝ) (hv : ‖v‖ = ρ) :
      (∑ i, (F 0 i)^2) < ∑ i, (F v i)^2 := by
    have hG := norm_le_referenceLoadResidual z hL v (hv.le.trans hρ')
    change ‖v‖ ≤ referenceSecantInverseCost r*‖G v‖ at hG
    have hFar := (hsmall.trans_le (hv ▸ hG))
    have hFar' := (mul_lt_mul_iff_of_pos_left (referenceSecantInverseCost_pos r)).mp hFar
    have he := norm_sub_le (F v-G v) (F v)
    have hfEq : F v-G v-F v = -(G v) := by abel
    rw [hfEq,norm_neg] at he
    have hp : ((r:ℝ)+2)*ε < ‖F v‖ := by
      linarith only [he,hFar',herr v hv.le]
    have h1 : 1 ≤ (r:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) r]
    have h3 : (r:ℝ)+2 ≤ ((r:ℝ)+2)^2 := by
      simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right h1 (zero_le_one.trans h1)
    have hnear : (∑ i, (F 0 i)^2) ≤ ((r:ℝ)+2)*ε^2 := by
      have hh := sum_le_sum (s:=(univ : Finset (Fin (r+2)))) fun i _ =>
        (sq_abs (F 0 i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
          ((Real.norm_eq_abs (F 0 i)) ▸ (norm_le_pi_norm (F 0) i |>.trans hF₀)) 2)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] using hh
    refine hnear.trans_lt ?_
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (sq_nonneg ε))
    rw [← mul_pow]
    exact (pow_lt_pow_left₀ hp (by positivity) (by decide : 2 ≠ 0)).trans_le (norm_sq_le_sum_sq _)
  refine exists_emptyCountStationary_of_boundary x ht hJ hJa hρ L z.v (width z.v) L
    z.width_pos z.weight_pos (fun v hv => ?_) hboundary
  rw [hchart]
  refine ⟨fun i => ?_,hcount v hv⟩
  have habs (j : Fin (r+2)) : |v j| ≤ 1/2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v j).trans (hv.trans hρ')
  exact (referenceChart_width_comparable z.v v z.neg habs i).2.1.trans_lt
    (div_neg_of_neg_of_pos (z.neg i) (by norm_num))

end
end Foulkes.FixedScale.Transition
