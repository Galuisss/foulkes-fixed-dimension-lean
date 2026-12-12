import Foulkes.FixedScale.BinaryCommonCounts
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators

namespace Foulkes.FixedScale

private theorem binary_k_add_one_le_two_pow (K : ℕ) : K+1 ≤ 2^K := by
  induction K with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ)^n := by positivity
    omega

/-- Summing the actual multinomial short-group weights over all
possible color counts incurs only an exponential cost in tail size. -/
theorem binaryWeightedMultinomial_sum_countSet_le (K i j : ℕ) :
    (∑ m ∈ binarySmallCountSet K i j, (Nat.multinomial Finset.univ m : ℝ)) ≤ (4 : ℝ)^K := by
  let w (v : Fin K) : ℝ := (1/2 : ℝ)^(v.val+1)
  let k := K-i-j
  let S := binarySmallCountSet K i j
  let l (m : Fin K → ℕ) := ∑ v, m v
  let F (m : Fin K → ℕ) : ℝ := Nat.multinomial Finset.univ m
  have hw₀ (v : Fin K) : 0 ≤ w v := by unfold w; positivity
  have hw : ∑ v : Fin K, w v ≤ 1 := by
    have hg := summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show (1/2 : ℝ) < 1 by norm_num)
    have hs : Summable (fun j : ℕ ↦ (1/2 : ℝ)^(j+1)) := by
      simpa only [pow_succ'] using hg.mul_left (1/2 : ℝ)
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (1/2 : ℝ)^(j+1))]
    refine (hs.sum_le_tsum (Finset.range K) (fun j _ ↦ by positivity)).trans_eq ?_
    simp_rw [pow_succ']
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hcount (m : Fin K → ℕ) (hm : m ∈ S) : binaryWeightedCounts m = k := by
    have hh := (Finset.mem_filter.mp hm).2
    unfold k
    omega
  have hk : k ≤ K := by unfold k; omega
  have hK (m : Fin K → ℕ) (hm : m ∈ S) : l m ≤ K :=
    (binaryWeightedCounts_ge_total m).trans ((hcount m hm).trans_le hk)
  have hweight (m : Fin K → ℕ) (hm : m ∈ S) : (∏ v : Fin K, w v^m v) = (1/2 : ℝ)^k := by
    unfold w
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum,← hcount m hm]
    rfl
  have hFiber (a : ℕ) : ∑ m ∈ S.filter (fun m ↦ l m = a), F m ≤ (2 : ℝ)^K := by
    let Sa := S.filter (fun m ↦ l m = a)
    have hmono : Sa ⊆ Finset.piAntidiag (Finset.univ : Finset (Fin K)) a := by
      intro m hm
      have he := (Finset.mem_filter.mp hm).2
      simpa [Finset.mem_piAntidiag,l] using he
    have hPow : (∑ m ∈ Sa, F m*∏ v : Fin K, w v^m v) ≤ (∑ v, w v)^a := by
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmono (fun m _ _ ↦
        mul_nonneg (by unfold F; positivity) (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hw₀ v) _))
    have he : (∑ m ∈ Sa, F m*∏ v : Fin K, w v^m v) = (∑ m ∈ Sa, F m)*(1/2 : ℝ)^k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun m hm ↦ by rw [hweight m (Finset.mem_filter.mp hm).1])
    rw [he] at hPow
    have hh := hPow.trans (pow_le_one₀ (Finset.sum_nonneg (fun v _ ↦ hw₀ v)) hw)
    have hpos : 0 < (2 : ℝ)^k := by positivity
    rw [one_div,inv_pow] at hh
    have h2 : (∑ m ∈ Sa, F m) ≤ (2 : ℝ)^k := by
      have h := mul_le_mul_of_nonneg_right hh hpos.le
      rw [mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one,one_mul] at h
      exact h
    exact h2.trans (pow_le_pow_right₀ (by norm_num) hk)
  have hRad := binary_k_add_one_le_two_pow K
  change (∑ m ∈ S, F m) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := l) (t := Finset.range (K+1))
    (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hK m hm))) F]
  calc
    _ ≤ ∑ _ ∈ Finset.range (K+1), (2 : ℝ)^K := Finset.sum_le_sum (fun a _ ↦ hFiber a)
    _ = ((K+1 : ℕ) : ℝ)*(2 : ℝ)^K := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ (2 : ℝ)^K*(2 : ℝ)^K := mul_le_mul_of_nonneg_right (by exact_mod_cast hRad) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

end Foulkes.FixedScale
