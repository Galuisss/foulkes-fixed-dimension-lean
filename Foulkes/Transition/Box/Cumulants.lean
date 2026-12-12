import Foulkes.Transition.Box.PowerMoments
import Foulkes.Transition.Box.Hessian

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
open scoped Classical
noncomputable section

variable {r d : ℕ}

def binaryThird (a : ℝ) :=
  exp a*(1+exp a)/(1-exp a)^3

theorem hasDerivAt_binaryCurvature {a : ℝ} (ha : a < 0) :
    HasDerivAt binaryCurvature (binaryThird a) a := by
  have hp := (sub_pos.mpr (exp_lt_one_iff.mpr ha)).ne'
  have h := (Real.hasDerivAt_exp a).div
    (((hasDerivAt_const a (1:ℝ)).sub (Real.hasDerivAt_exp a)).pow 2) (pow_ne_zero 2 hp)
  change HasDerivAt (fun t : ℝ => exp t/(1-exp t)^2) _ a
  convert h using 1
  unfold binaryThird
  simp only [Pi.pow_apply,Pi.sub_apply,zero_sub,pow_one,Nat.reduceSub,Nat.cast_ofNat]
  field_simp
  ring

theorem curvature_hasSum {a : ℝ} (ha : a < 0) :
    HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)*(exp a)^(n+1)) (binaryCurvature a) := by
  have hh : ‖exp a‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact exp_lt_one_iff.mpr ha
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hh
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [binaryCurvature] using h

theorem third_hasSum {a : ℝ} (ha : a < 0) :
    HasSum (fun n : ℕ => (((n+1:ℕ):ℝ))^2*(exp a)^(n+1)) (binaryThird a) := by
  have hh : ‖exp a‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact exp_lt_one_iff.mpr ha
  have h := hasSum_sq_mul_geometric_of_norm_lt_one hh
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [binaryThird] using h

namespace Rectangle
variable (B : Rectangle r d) {S : Finset (Atom r d)}
    {u c U : ℝ} {v : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

def cumulant (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ)
    (k : Fin (r+2) → ℕ) (F : ℝ → ℝ) : ℝ :=
  ∑ α ∈ S, F (affineColorLog α u v) * ∏ i, B.scaledOccupation α i ^ k i

theorem cumulant_hasSum {F : ℝ → ℝ} {s : ℕ}
    (h : ∀ α ∈ S, HasSum (fun n : ℕ => (((n+1:ℕ):ℝ))^s * (atomRadius u v α)^(n+1))
      (F (affineColorLog α u v))) (k : Fin (r+2) → ℕ) :
    HasSum (fun n : ℕ => (((n+1:ℕ):ℝ))^s * powerMoment S B.width u v (n+1) k)
      (B.cumulant S u v k F) := by
  have hh := hasSum_sum (s:=S) (fun α hα => (h α hα).mul_right
    (∏ i, B.scaledOccupation α i ^ k i))
  refine hh.congr_fun (fun n => ?_)
  unfold powerMoment scaledOccupation
  simp only [mul_sum,mul_assoc]

theorem covariance_hasSum (hp : ∀ α ∈ S, atomRadius u v α < 1) (k : Fin (r+2) → ℕ) :
    HasSum (fun n : ℕ => ((n+1:ℕ):ℝ) * powerMoment S B.width u v (n+1) k)
      (B.cumulant S u v k binaryCurvature) := by
  simpa only [pow_one] using B.cumulant_hasSum (s:=1) (F:=binaryCurvature)
    (S:=S) (u:=u) (v:=v)
    (fun α hα => by simpa only [pow_one,atomRadius] using curvature_hasSum (exp_lt_one_iff.mp (hp α hα))) k

theorem thirdCumulant_hasSum (hp : ∀ α ∈ S, atomRadius u v α < 1) (k : Fin (r+2) → ℕ) :
    HasSum (fun n : ℕ => (((n+1:ℕ):ℝ))^2 * powerMoment S B.width u v (n+1) k)
      (B.cumulant S u v k binaryThird) :=
  B.cumulant_hasSum (fun α hα => third_hasSum (exp_lt_one_iff.mp (hp α hα))) k

theorem powerMoment_support_sum_le (h : B.UpperRadii u v e c U)
    (T : Finset (Finset (Fin (r+2)))) (hT : ∀ α ∈ S, occupied α ∈ T)
    (H : ℕ) (k : Fin (r+2) → ℕ) (hH : 0 < H) :
    powerMoment S B.width u v H k ≤
      exp ((H:ℝ)*u) * ∑ I ∈ T, B.supportMomentBound c U e I H k := by
  have hh : powerMoment S B.width u v H k =
      ∑ I ∈ T, powerMoment (S.filter fun α => occupied α=I) B.width u v H k := by
    unfold powerMoment
    exact (sum_fiberwise_of_maps_to hT _).symm
  rw [hh,mul_sum]
  exact sum_le_sum fun I _ => B.powerMoment_onSupport_le h I H k hH

def seriesEnvelope (T : Finset (Finset (Fin (r+2)))) (u c U : ℝ) (e : Fin (r+2) → ℝ)
    (k : Fin (r+2) → ℕ) (s n : ℕ) : ℝ :=
  (((n+1:ℕ):ℝ)^s) * (exp (((n+1:ℕ):ℝ)*u) * ∑ I ∈ T, B.supportMomentBound c U e I (n+1) k)

theorem cumulant_le_seriesEnvelope {F : ℝ → ℝ} {s : ℕ}
    (h : B.UpperRadii u v e c U) (T : Finset (Finset (Fin (r+2))))
    (hT : ∀ α ∈ S, occupied α ∈ T) (k : Fin (r+2) → ℕ)
    (hF : HasSum (fun n : ℕ => (((n+1:ℕ):ℝ))^s * powerMoment S B.width u v (n+1) k)
      (B.cumulant S u v k F))
    (hSum : Summable (B.seriesEnvelope T u c U e k s)) :
    B.cumulant S u v k F ≤ ∑' n, B.seriesEnvelope T u c U e k s n := by
  rw [← hF.tsum_eq]
  exact hF.summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
    (B.powerMoment_support_sum_le h T hT (n+1) k (Nat.succ_pos _)) (by positivity)) hSum

theorem supportMomentBound_nonneg (h : B.UpperRadii u v e c U)
    (I : Finset (Fin (r+2))) (H : ℕ) (k : Fin (r+2) → ℕ) :
    0 ≤ B.supportMomentBound c U e I H k := by
  have hC := h.decay
  have hU := h.multiple
  unfold supportMomentBound supportCoefficient
  refine mul_nonneg (prod_nonneg (fun i _ => ?_)) (prod_nonneg (fun i _ => ?_))
  · have := h.odds i
    positivity
  · split <;> positivity

theorem supportMomentBound_le (h : B.UpperRadii u v e c U)
    (I : Finset (Fin (r+2))) (H : ℕ) (k : Fin (r+2) → ℕ) (hH : 0 < H) :
    B.supportMomentBound c U e I H k ≤
      ∏ i ∈ I, supportCoefficient c U (k i)*e i*(B.width i:ℝ) := by
  have hC := h.decay
  have hU := h.multiple
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hH
  let A (i : Fin (r+2)) := supportCoefficient c U (k i)*e i*(B.width i:ℝ)
  let τ (i : Fin (r+2)) := c/(4*(B.width i:ℝ))
  have hA i : 0 ≤ A i := by have := h.odds i; unfold A supportCoefficient; positivity
  have hτ i : 0 ≤ τ i := by unfold τ; positivity
  have hm (i : Fin (r+2)) : A i / (H:ℝ)^(k i+1) * exp (-(τ i*(H:ℝ))) ≤ A i := by
    refine (mul_le_of_le_one_right (div_nonneg (hA i) (by positivity)) ?_).trans
      (div_le_self (hA i) (one_le_pow₀ hH1))
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hτ i) (Nat.cast_nonneg _)))
  have h₀ : ∏ i ∈ univ \ I, (if k i=0 then (1:ℝ) else 0) ≤ 1 :=
    prod_le_one₀ (fun _ _ => by split <;> norm_num) (fun _ _ => by split <;> norm_num)
  unfold supportMomentBound
  have hprod : (∏ i ∈ I, A i / (H:ℝ)^(k i+1) * exp (-(τ i*(H:ℝ)))) ≤ ∏ i ∈ I, A i :=
    prod_le_prod₀ (fun i _ => mul_nonneg (div_nonneg (hA _) (by positivity)) (exp_pos _).le)
      (fun i _ => hm i)
  have he : ∀ i, -(c*(H:ℝ)/(4*(B.width i:ℝ))) = -(τ i*(H:ℝ)) := fun i => by unfold τ; ring
  simp_rw [he]
  exact (mul_le_of_le_one_right (prod_nonneg (fun i _ =>
    mul_nonneg (div_nonneg (hA i) (by positivity)) (exp_pos _).le)) h₀).trans hprod

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
