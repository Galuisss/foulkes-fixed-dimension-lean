import Foulkes.Transition.Box.Cumulants
import Mathlib.Analysis.PSeries

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real Filter Topology
open scoped Classical
noncomputable section

namespace Rectangle
variable {r d : ℕ} (B : Rectangle r d) {S : Finset (Atom r d)}
    {u c U : ℝ} {v : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

def supportAmplitude (c U : ℝ) (e : Fin (r+2) → ℝ) (I : Finset (Fin (r+2)))
    (k : Fin (r+2) → ℕ) :=
  ∏ i ∈ I, supportCoefficient c U (k i)*e i*(B.width i:ℝ)

def supportRate (u c : ℝ) (I : Finset (Fin (r+2))) :=
  -u+∑ i ∈ I, c/(4*(B.width i:ℝ))

def supportDegree (I : Finset (Fin (r+2))) (k : Fin (r+2) → ℕ) :=
  ∑ i ∈ I, (k i+1)

def outsideFactor (I : Finset (Fin (r+2))) (k : Fin (r+2) → ℕ) : ℝ :=
  ∏ i ∈ univ \ I, if k i=0 then 1 else 0

theorem outsideFactor_unit (I : Finset (Fin (r+2))) (k : Fin (r+2) → ℕ) :
    outsideFactor I k ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg (fun _ _ => by split <;> norm_num),
    prod_le_one₀ (fun _ _ => by split <;> norm_num) (fun _ _ => by split <;> norm_num)⟩

theorem supportAmplitude_nonneg (h : B.UpperRadii u v e c U)
    (I : Finset (Fin (r+2))) (k : Fin (r+2) → ℕ) :
    0 ≤ B.supportAmplitude c U e I k := by
  unfold supportAmplitude supportCoefficient
  apply prod_nonneg
  intro i _
  have := h.multiple
  have := h.decay
  have := h.odds i
  positivity

theorem supportRate_pos (h : B.UpperRadii u v e c U) {I : Finset (Fin (r+2))}
    (hn : u < 0 ∨ I.Nonempty) : 0 < B.supportRate u c I := by
  have hp (i : Fin (r+2)) : 0 < c/(4*(B.width i:ℝ)) := by
    have := B.width_pos i
    exact div_pos h.decay (by positivity)
  unfold supportRate
  rcases hn with hu|hI
  · exact add_pos_of_pos_of_nonneg (neg_pos.mpr hu) (sum_nonneg fun _ _ => (hp _).le)
  · exact add_pos_of_nonneg_of_pos (neg_nonneg.mpr h.count)
      (sum_pos (fun _ _ => hp _) hI)

theorem scaled_supportMomentBound_eq (I : Finset (Fin (r+2))) (H : ℕ) (k : Fin (r+2) → ℕ) :
    exp ((H:ℝ)*u) * B.supportMomentBound c U e I H k =
      B.supportAmplitude c U e I k / (H:ℝ)^(supportDegree I k) *
        exp (-(B.supportRate u c I)*(H:ℝ)) * outsideFactor I k := by
  unfold supportMomentBound supportAmplitude supportRate supportDegree outsideFactor
  rw [prod_mul_distrib,prod_div_distrib,prod_pow_eq_pow_sum,← exp_sum]
  have hsum : (∑ i ∈ I, -(c*(H:ℝ)/(4*(B.width i:ℝ)))) =
      -(H:ℝ) * ∑ i ∈ I, c/(4*(B.width i:ℝ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum,show -(-u+∑ i ∈ I, c/(4*(B.width i:ℝ)))*(H:ℝ) =
    (H:ℝ)*u + -(H:ℝ) * ∑ i ∈ I, c/(4*(B.width i:ℝ)) by ring,exp_add]
  ring

theorem seriesEnvelope_eq (T : Finset (Finset (Fin (r+2))))
    (k : Fin (r+2) → ℕ) (s n : ℕ) :
    B.seriesEnvelope T u c U e k s n =
      ∑ I ∈ T, (((n+1:ℕ):ℝ)^s) *
        (B.supportAmplitude c U e I k / (((n+1:ℕ):ℝ)^(supportDegree I k)) *
          exp (-(B.supportRate u c I)*((n+1:ℕ):ℝ))*outsideFactor I k) := by
  unfold seriesEnvelope
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun I _ => by rw [B.scaled_supportMomentBound_eq I (n+1) k]

theorem seriesEnvelope_summable (h : B.UpperRadii u v e c U)
    (T : Finset (Finset (Fin (r+2)))) (hT : u < 0 ∨ ∀ I ∈ T, I.Nonempty)
    (k : Fin (r+2) → ℕ) (s : ℕ) :
    Summable (B.seriesEnvelope T u c U e k s) := by
  change Summable (fun n => B.seriesEnvelope T u c U e k s n)
  simp_rw [B.seriesEnvelope_eq T k s]
  apply summable_sum
  intro I hI
  let A := B.supportAmplitude c U e I k
  let γ := B.supportRate u c I
  have hA : 0 ≤ A := B.supportAmplitude_nonneg h I k
  have hγ : 0 < γ := B.supportRate_pos h (hT.imp id (fun h' => h' I hI))
  have hp : ‖exp (-γ)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (neg_neg_of_pos hγ)
  have hBase := summable_pow_mul_geometric_of_norm_lt_one s hp
  have hShift := ((summable_nat_add_iff 1).mpr hBase).mul_left A
  refine hShift.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · change 0 ≤ ((n+1:ℕ):ℝ)^s *
      (A / ((n+1:ℕ):ℝ)^(supportDegree I k) * exp (-γ*((n+1:ℕ):ℝ))*outsideFactor I k)
    have := (outsideFactor_unit I k).1
    positivity
  · change ((n+1:ℕ):ℝ)^s *
      (A / ((n+1:ℕ):ℝ)^(supportDegree I k) * exp (-γ*((n+1:ℕ):ℝ))*outsideFactor I k) ≤
        A*(((n+1:ℕ):ℝ)^s * exp (-γ)^(n+1))
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    have hA' : A / ((n+1:ℕ):ℝ)^(supportDegree I k) ≤ A := div_le_self hA (one_le_pow₀ hn)
    have he : exp (-γ*((n+1:ℕ):ℝ)) = exp (-γ)^(n+1) := by rw [mul_comm,exp_nat_mul]
    rw [he]
    have ht := mul_le_mul_of_nonneg_right hA' (pow_nonneg (exp_pos (-γ)).le (n+1))
    have hx := (mul_le_of_le_one_right (by positivity : 0 ≤
      A / ((n+1:ℕ):ℝ)^(supportDegree I k) * exp (-γ)^(n+1))
      (outsideFactor_unit I k).2).trans ht
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)

theorem covariance_upper_series (h : B.UpperRadii u v e c U) (T : Finset (Finset (Fin (r+2))))
    (hT : ∀ α ∈ S, occupied α ∈ T) (hT' : u < 0 ∨ ∀ I ∈ T, I.Nonempty)
    (hp : ∀ α ∈ S, atomRadius u v α < 1) (k : Fin (r+2) → ℕ) :
    B.cumulant S u v k binaryCurvature ≤ ∑' n, B.seriesEnvelope T u c U e k 1 n := by
  apply B.cumulant_le_seriesEnvelope h T hT k
  · simpa only [pow_one] using B.covariance_hasSum hp k
  · exact B.seriesEnvelope_summable h T hT' k 1

theorem thirdCumulant_upper_series (h : B.UpperRadii u v e c U) (T : Finset (Finset (Fin (r+2))))
    (hT : ∀ α ∈ S, occupied α ∈ T) (hT' : u < 0 ∨ ∀ I ∈ T, I.Nonempty)
    (hp : ∀ α ∈ S, atomRadius u v α < 1) (k : Fin (r+2) → ℕ) :
    B.cumulant S u v k binaryThird ≤ ∑' n, B.seriesEnvelope T u c U e k 2 n :=
  B.cumulant_le_seriesEnvelope h T hT k (B.thirdCumulant_hasSum hp k)
    (B.seriesEnvelope_summable h T hT' k 2)

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
