import Foulkes.FixedScale.Scales
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

namespace Foulkes.FixedScale

open Polynomial

private noncomputable def gapCross {r : ℕ} (x b : Fin r → ℝ) (p q : Fin r × Fin r) : Polynomial ℝ :=
  (C ((x p.1 - x p.2)*b q.2) * X ^ q.2.val - C ((x p.1 - x p.2)*b q.1) * X ^ q.1.val) -
    (C ((x q.1 - x q.2)*b p.2) * X ^ p.2.val - C ((x q.1 - x q.2)*b p.1) * X ^ p.1.val)

private theorem gapCross_ne_zero {r : ℕ} (x b : Fin r → ℝ) (hb : ∀ i, 0 < b i) {p q : Fin r × Fin r}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hxp : x p.2 < x p.1) (hxq : x q.2 < x q.1)
    (hne : p ≠ q) : gapCross x b p q ≠ 0 := by
  intro hz
  have hcoeff (i : Fin r) :
      ((if i = q.2 then x p.1 - x p.2 else 0) - (if i = q.1 then x p.1 - x p.2 else 0)) -
        ((if i = p.2 then x q.1 - x q.2 else 0) - (if i = p.1 then x q.1 - x q.2 else 0)) = 0 := by
    apply (mul_eq_zero.mp (show _ * b i = 0 from ?_)).resolve_right (hb i).ne'
    have h := congrArg (fun f : Polynomial ℝ => f.coeff i.val) hz
    simp only [gapCross, coeff_sub, coeff_C_mul_X_pow, Fin.val_inj, coeff_zero] at h
    have ht (j : Fin r) (c : ℝ) :
        (if i=j then c else 0)*b i = if i=j then c*b j else 0 := by
      by_cases he : i=j <;> simp [he]
    rw [sub_mul,sub_mul,sub_mul,ht,ht,ht,ht]
    exact h
  have he₁ : p.1 = q.1 := by
    by_contra hne₁
    obtain hlt | hlt := lt_or_gt_of_ne hne₁
    · have h := hcoeff p.1
      simp only [(hlt.trans hq).ne, hlt.ne, hp.ne, ite_false, ite_true] at h
      linarith
    · have h := hcoeff q.1
      simp only [hq.ne, (hlt.trans hp).ne, hlt.ne, ite_false, ite_true] at h
      linarith
  apply hne
  refine Prod.ext he₁ ?_
  by_contra hne₂
  have h := hcoeff p.2
  simp only [hne₂, ← he₁, hp.ne', ite_false, ite_true] at h
  linarith [show x q.2 < x p.1 by rwa [he₁]]

/-- A bounded power direction separates the positive ratios of the gaps on any
finite list of ordered pairs. -/
theorem exists_scaled_direction {r : ℕ} (x b : Fin r → ℝ)
    (hb : ∀ i, 0 < b i) (hmono : Monotone b) (P : Finset (Fin r × Fin r))
    (h : ∀ p ∈ P, p.1 < p.2 ∧ x p.2 < x p.1) :
    ∃ v : Fin r → ℝ, (∀ i, |v i| ≤ 3 ^ r * b i) ∧ (∀ p ∈ P, b p.2 ≤ v p.2 - v p.1) ∧
      Set.InjOn (fun p : Fin r × Fin r => (x p.1 - x p.2) / (v p.2 - v p.1)) (↑P) := by
  classical
  have hL := h
  let A : Finset ℝ := (P ×ˢ P).biUnion fun pq => (gapCross x b pq.1 pq.2).roots.toFinset
  obtain ⟨t,ht,havoid⟩ := (Set.Ioo_infinite (show (2 : ℝ) < 3 by norm_num)).exists_notMem_finite
    A.finite_toSet
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have ht1 : 1 ≤ t := by linarith [ht.1]
  let v (i : Fin r) := t ^ i.val * b i
  have hgap (p : Fin r × Fin r) (hp : p ∈ P) : b p.2 ≤ v p.2 - v p.1 := by
    have hp' : p.1.val < p.2.val := (h p hp).1
    have htmin : (1 : ℝ) ≤ t - 1 := by linarith [ht.1]
    have he := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := p.1.val) ht1) htmin
    rw [mul_sub, mul_one, ← pow_succ] at he
    have h := he.trans (sub_le_sub_right (pow_le_pow_right₀ ht1 (Nat.succ_le_of_lt hp')) _)
    unfold v
    linarith only [mul_le_mul_of_nonneg_right h (hb p.2).le,
      mul_le_mul_of_nonneg_left (hmono (hL p hp).1.le) (pow_nonneg ht0 p.1.val)]
  refine ⟨v, fun i => ?_, hgap, ?_⟩
  · rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _) (hb i).le)]
    apply mul_le_mul_of_nonneg_right _ (hb _).le
    exact (pow_le_pow_left₀ ht0 ht.2.le _).trans (pow_le_pow_right₀ (by norm_num) i.isLt.le)
  · intro p hp q hq he
    by_contra hne
    have hp' := h p hp
    have hq' := h q hq
    have hn := gapCross_ne_zero x b hb hp'.1 hq'.1 hp'.2 hq'.2 hne
    have hz : (gapCross x b p q).eval t = 0 := by
      have hd₁ : v p.2 - v p.1 ≠ 0 := ne_of_gt ((hb p.2).trans_le (hgap p hp))
      have hd₂ : v q.2 - v q.1 ≠ 0 := ne_of_gt ((hb q.2).trans_le (hgap q hq))
      have hcross := (div_eq_div_iff hd₁ hd₂).1 he
      simp [gapCross]
      unfold v at hcross
      linarith only [hcross]
    apply havoid
    exact Finset.mem_biUnion.2 ⟨(p,q), Finset.mem_product.2 ⟨hp,hq⟩,
      Multiset.mem_toFinset.2 ((mem_roots hn).2 hz)⟩

/-- A bounded power direction separates the positive ratios of the gaps on any
finite list of ordered pairs. -/
theorem exists_gap_direction {r : ℕ} (x : Fin r → ℝ) (P : Finset (Fin r × Fin r))
    (h : ∀ p ∈ P, p.1 < p.2 ∧ x p.2 < x p.1) :
    ∃ v : Fin r → ℝ, (∀ i, |v i| ≤ 3 ^ r) ∧ (∀ p ∈ P, 1 ≤ v p.2 - v p.1) ∧
      Set.InjOn (fun p : Fin r × Fin r => (x p.1 - x p.2) / (v p.2 - v p.1)) (↑P) := by
  simpa using exists_scaled_direction x (fun _ => 1) (fun _ => zero_lt_one) monotone_const P h

end Foulkes.FixedScale
