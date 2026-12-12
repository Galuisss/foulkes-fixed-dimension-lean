import Foulkes.Transition.EmptyTaylor.Cauchy
import Foulkes.Transition.CountCentralCorrection

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}

def coefficient (F : ℂ → ℂ) (n : ℕ) := (n.factorial:ℂ)⁻¹*iteratedDeriv n F 0

def moment (s : ℝ) (a : ℕ → ℂ) (n : ℕ) := ∑' j : ℕ, ((j:ℂ)-s)^n*a j

def pair (k : ℕ) (F : ℂ → ℂ) (m : ℕ → ℂ) := ∑ n ∈ range (k+1),coefficient F n*m n

def higher (k : ℕ) (F : ℂ → ℂ) (m : ℕ → ℂ) :=
  ∑ n ∈ range k,coefficient F (n+1)*m (n+1)

theorem pair_eq (k : ℕ) (F : ℂ → ℂ) (m : ℕ → ℂ) :
    pair k F m = F 0*m 0+higher k F m := by
  rw [pair,sum_range_succ',add_comm]
  simp only [higher,coefficient,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul]

theorem pair_factor {F : ℂ → ℂ} {m u : ℕ → ℂ} {c : ℂ} (k : ℕ)
    (h : ∀ n, m n = c*u n) : pair k F m = c*pair k F u := by
  rw [pair,pair,mul_sum]
  exact sum_congr rfl fun n _ => by rw [h,mul_left_comm]

theorem norm_higher_le {F : ℂ → ℂ} {m : ℕ → ℂ} {R D C P : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hle : D ≤ R) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hf : ∀ n, ‖coefficient F n‖ ≤ C/R^n)
    (hm : ∀ n, 1 ≤ n → n ≤ k → ‖m n‖ ≤ (n.factorial:ℝ)*P*D^n) :
    ‖higher k F m‖ ≤ k*(k.factorial:ℝ)*C*P*(D/R) := by
  have hh (n) (hn : n ∈ range k) :
      ‖coefficient F (n+1)*m (n+1)‖ ≤ (k.factorial:ℝ)*C*P*(D/R) := by
    have hnk : n+1 ≤ k := mem_range.mp hn
    have ha : ((n+1).factorial:ℝ) ≤ k.factorial := Nat.cast_le.mpr (Nat.factorial_le hnk)
    have hd : (D/R)^(n+1) ≤ D/R := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ((div_le_one hR).mpr hle))
    rw [norm_mul]
    refine (mul_le_mul (hf _) (hm _ (by omega) hnk) (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = ((n+1).factorial:ℝ)*C*P*(D/R)^(n+1) := by rw [div_pow];ring
      _ ≤ _ := by gcongr
  exact (norm_sum_le _ _).trans ((sum_le_sum hh).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul];ring))

theorem norm_pair_error {F : ℂ → ℂ} {s : ℝ} {a : ℕ → ℂ} {S : Finset ℕ} {B T E : ℝ}
    (hB : 0 ≤ B) (hf : ∀ n ≤ k, ‖coefficient F n‖ ≤ B)
    (hr : ∀ j ∈ S, ‖F ((j:ℂ)-s)-countTaylor F k ((j:ℂ)-s)‖ ≤ E)
    (hs : ∀ n ≤ k, Summable fun j : ℕ => ‖((j:ℂ)-s)^n*a j‖)
    (ht : ∀ n ≤ k, (∑' j : {j // j ∉ S}, ‖((j.val:ℂ)-s)^n*a j.val‖) ≤ T) :
    ‖(∑ j ∈ S,F ((j:ℂ)-s)*a j)-pair k F (moment s a)‖ ≤
      E*(∑ j ∈ S,‖a j‖)+((k:ℝ)+1)*B*T := by
  let Z (j : ℕ) := (j:ℂ)-s
  let P (n : ℕ) := ∑ j ∈ S, Z j^n*a j
  have he : ∑ j ∈ S, countTaylor F k (Z j)*a j = pair k F P := by
    simp only [countTaylor,pair,coefficient,P,sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ j ∈ S, countTaylor F k (Z j)*a j) _).trans (add_le_add ?_ ?_)
  · rw [← sum_sub_distrib,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hr j hj) (norm_nonneg _)
  rw [he,pair,pair,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _ ∈ range (k+1), B*T) ?_ ?_)
  · refine sum_le_sum fun n hn => ?_
    have hl : n ≤ k := Nat.le_of_lt_succ (mem_range.mp hn)
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hf n hl) ((norm_partialCenteredMoment_sub_tsum_le S s a n
      (hs _ hl)).trans (ht n hl)) (norm_nonneg _) hB
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

/-- Truncate the axis functions and sum their moments against the full
color series. The tails and the Taylor error receive the same power saving. -/
theorem norm_pair_power {F : ℂ → ℂ} {s : ℝ} {a : ℕ → ℂ} {S : Finset ℕ}
    {A ε P B T V : ℝ}
    (ha : 1 ≤ A) (hε : 0 < ε) (hsep : 2 ≤ A^(2*ε)) (hk : P ≤ (2*ε)*(k+1))
    (hB : 0 ≤ B) (hf : DifferentiableOn ℂ F (Metric.closedBall 0 (A^(1/2+4*ε))))
    (hb : ∀ w ∈ Metric.sphere (0:ℂ) (A^(1/2+4*ε)), ‖F w‖ ≤ B)
    (hS : ∀ j ∈ S, |(j:ℝ)-s| ≤ A^(1/2+2*ε))
    (hv : ∑ j ∈ S, ‖a j‖ ≤ V)
    (hs : ∀ n ≤ k, Summable fun j : ℕ => ‖((j:ℂ)-s)^n*a j‖)
    (ht : ∀ n ≤ k, (∑' j : {j // j ∉ S}, ‖((j.val:ℂ)-s)^n*a j.val‖) ≤ T) :
    ‖(∑ j ∈ S,F ((j:ℂ)-s)*a j)-pair k F (moment s a)‖ ≤
      2*B*A^(-P)*V+((k:ℝ)+1)*B*T := by
  have ha' := zero_lt_one.trans_le ha
  refine le_trans (norm_pair_error (E:=2*B*A^(-P)) hB ?_ ?_ hs ht)
    (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) le_rfl)
  · intro n _
    exact (EmptyTaylor.norm_countCoeff_le (by positivity) hf hb n).trans (div_le_self hB
      (one_le_pow₀ (one_le_rpow ha (by positivity))))
  intro j hj
  apply EmptyTaylor.norm_sub_countTaylor_power_le ha hB hsep hk hf hb
  simpa only [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    using hS j hj

end
end Foulkes.FixedScale.Transition.EmptyExpansion
