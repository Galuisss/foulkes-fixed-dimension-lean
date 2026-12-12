import Foulkes.Transition.Box.SeriesBound
import Foulkes.FixedScale.Spatial.Geometric

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real Filter Topology
open scoped Classical
noncomputable section

namespace Rectangle
variable {r d : ℕ} (B : Rectangle r d) {S : Finset (Atom r d)}
    {u c U : ℝ} {v : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

theorem outsideFactor_zero {I : Finset (Fin (r+2))} {k : Fin (r+2) → ℕ}
    {i : Fin (r+2)} (hi : i ∉ I) (hk : k i ≠ 0) : outsideFactor I k = 0 := by
  unfold outsideFactor
  exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _,hi⟩) (ite_eq_right hk)

theorem seriesEnvelope_spatial_le (h : B.UpperRadii u v e c U)
    (T : Finset (Finset (Fin (r+2)))) (k : Fin (r+2) → ℕ) (s n : ℕ)
    (hk : s+1 ≤ ∑ i, k i) :
    B.seriesEnvelope T u c U e k s n ≤
      (∑ I ∈ T, B.supportAmplitude c U e I k * outsideFactor I k)/((n:ℝ)+1)^2 := by
  rw [B.seriesEnvelope_eq T k s,Finset.sum_div]
  apply sum_le_sum
  intro I _
  by_cases hI : ∀ i ∉ I, k i = 0
  · let H : ℝ := (n+1:ℕ)
    let A := B.supportAmplitude c U e I k
    let f := outsideFactor I k
    have hH : 0 < H := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hH₁ : 1 ≤ H := by
      change (1:ℝ) ≤ ((n+1:ℕ):ℝ)
      exact_mod_cast (show 1 ≤ n+1 by omega)
    have hA : 0 ≤ A := B.supportAmplitude_nonneg h I k
    have hf : 0 ≤ f := (outsideFactor_unit I k).1
    have hsum : ∑ i ∈ I, k i = ∑ i, k i :=
      sum_subset (subset_univ _) (fun i _ hi => hI i hi)
    have hI₁ : 1 ≤ I.card := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hzero
      rw [card_eq_zero.mp hzero,sum_empty] at hsum
      omega
    have hD : s+2 ≤ supportDegree I k := by
      unfold supportDegree
      have hone : ∑ _i ∈ I, (1:ℕ) = I.card := by simp
      rw [sum_add_distrib,hsum,hone]
      omega
    have hδ : 0 ≤ B.supportRate u c I := by
      unfold supportRate
      exact add_nonneg (neg_nonneg.mpr h.count) (sum_nonneg
        (fun _ _ => div_nonneg h.decay.le (by positivity)))
    have hExp : exp (-(B.supportRate u c I)*H) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hH.le)
    have hpow := pow_le_pow_right₀ hH₁ hD
    have hden : A/H^(supportDegree I k) ≤ A/H^(s+2) :=
      div_le_div_of_nonneg_left hA (pow_pos hH _) hpow
    change H^s * (A/H^(supportDegree I k) * exp (-(B.supportRate u c I)*H) * f) ≤
      A*f/((n:ℝ)+1)^2
    have hterm := (mul_le_of_le_one_right (div_nonneg hA (pow_nonneg hH.le _)) hExp).trans hden
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm hf) (pow_nonneg hH.le _)).trans_eq ?_
    rw [pow_add]
    have he : H = (n:ℝ)+1 := by unfold H; push_cast; rfl
    rw [← he]
    field_simp
  · push Not at hI
    obtain ⟨i,hi,hzero⟩ := hI
    simp [outsideFactor_zero hi hzero]

theorem summable_shifted_inv_sq : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) := summable_one_div_nat_pow.mpr (by decide)
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem tsum_shifted_inv_sq_le : ∑' n : ℕ, 1/((n:ℝ)+1)^2 ≤ 2 := by
  have ht := summable_shifted_inv_sq.hasSum.tendsto_sum_nat
  exact le_of_tendsto ht (Eventually.of_forall Spatial.sum_inv_shift_sq)

theorem spatial_cumulant_upper {F : ℝ → ℝ} {s : ℕ}
    (h : B.UpperRadii u v e c U) (T : Finset (Finset (Fin (r+2))))
    (hT : ∀ α ∈ S, occupied α ∈ T) (k : Fin (r+2) → ℕ)
    (hk : s+1 ≤ ∑ i, k i)
    (hF : HasSum (fun n : ℕ => (((n+1:ℕ):ℝ))^s * powerMoment S B.width u v (n+1) k)
      (B.cumulant S u v k F)) :
    B.cumulant S u v k F ≤
      2*(∑ I ∈ T, B.supportAmplitude c U e I k*outsideFactor I k) := by
  let A := ∑ I ∈ T, B.supportAmplitude c U e I k*outsideFactor I k
  have hA : 0 ≤ A := sum_nonneg fun I _ =>
    mul_nonneg (B.supportAmplitude_nonneg h I k) (outsideFactor_unit I k).1
  have hS := summable_shifted_inv_sq.mul_left A
  have hle := hF.summable.tsum_le_tsum (g:=fun n : ℕ => A*(1/((n:ℝ)+1)^2)) (fun n =>
    (mul_le_mul_of_nonneg_left (B.powerMoment_support_sum_le h T hT (n+1) k (Nat.succ_pos _))
      (by positivity)).trans ((B.seriesEnvelope_spatial_le h T k s n hk).trans_eq (by unfold A; ring))) hS
  rw [hF.tsum_eq,tsum_mul_left] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_left tsum_shifted_inv_sq_le hA).trans_eq (mul_comm _ _))

/-- Spatial covariance is bounded without a distance-to-pole loss. -/
theorem spatial_covariance_upper (h : B.UpperRadii u v e c U)
    (T : Finset (Finset (Fin (r+2)))) (hT : ∀ α ∈ S, occupied α ∈ T)
    (hp : ∀ α ∈ S, atomRadius u v α < 1) (k : Fin (r+2) → ℕ) (hk : 2 ≤ ∑ i, k i) :
    B.cumulant S u v k binaryCurvature ≤
      2*(∑ I ∈ T, B.supportAmplitude c U e I k*outsideFactor I k) := by
  apply B.spatial_cumulant_upper (s:=1) h T hT k hk
  simpa only [pow_one] using B.covariance_hasSum hp k

theorem spatial_third_upper (h : B.UpperRadii u v e c U)
    (T : Finset (Finset (Fin (r+2)))) (hT : ∀ α ∈ S, occupied α ∈ T)
    (hp : ∀ α ∈ S, atomRadius u v α < 1) (k : Fin (r+2) → ℕ) (hk : 3 ≤ ∑ i, k i) :
    B.cumulant S u v k binaryThird ≤
      2*(∑ I ∈ T, B.supportAmplitude c U e I k*outsideFactor I k) :=
  B.spatial_cumulant_upper h T hT k hk (B.thirdCumulant_hasSum hp k)

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
