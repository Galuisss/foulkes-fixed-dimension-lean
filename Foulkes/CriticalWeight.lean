import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic

namespace Foulkes

open LieModule Module

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {h e f : L}

local notation "D" => toEnd K L M f
local notation "E" => toEnd K L M e

private theorem weight_lower (t : IsSl2Triple h e f) {v : M} {w : K}
    (hv : ⁅h, v⁆ = w • v) (n : ℕ) :
    ⁅h, (D ^ n) v⁆ = (w - 2 * n) • (D ^ n) v := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie,
      t.lie_lie_smul_f K, ← neg_smul, smul_lie, ih, lie_smul, ← add_smul]
    congr 1
    push_cast
    ring

private theorem raise_lower (t : IsSl2Triple h e f) {v : M} {w : K}
    (hv : ⁅h, v⁆ = w • v) (n : ℕ) :
    ⁅e, (D ^ (n + 1)) v⁆ =
      (D ^ (n+1)) (E v) + (((n : K) + 1) * (w - n)) • (D ^ n) v := by
  induction n with
  | zero =>
    simp only [pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, zero_add,
      sub_zero, one_mul, toEnd_apply_apply]
    rw [leibniz_lie, t.lie_e_f, hv, add_comm]
  | succ n ih =>
    rw [pow_succ' D (n+1), Module.End.mul_apply, toEnd_apply_apply, leibniz_lie,
      t.lie_e_f, weight_lower t hv, ih, lie_add, lie_smul, Module.End.mul_apply,
      toEnd_apply_apply, add_left_comm]
    have hf : ⁅f, (D ^ n) v⁆ = (D ^ (n+1)) v := by rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    rw [hf, ← add_smul]
    congr 2
    push_cast
    ring

/-- Raising the input once increases the length of a vanishing lowering string by at most one. -/
private theorem lower_raise_zero (t : IsSl2Triple h e f) {v : M} {w : K}
    (hv : ⁅h, v⁆ = w • v) {n : ℕ} (hn : (D ^ n) v = 0) :
    (D ^ (n+1)) (E v) = 0 := by
  have hnext : (D ^ (n+1)) v = 0 := by rw [pow_succ', Module.End.mul_apply, hn, map_zero]
  simpa [hn, hnext] using (raise_lower t hv n).symm

private theorem raised_lower_zero (t : IsSl2Triple h e f) {v : M} {w : K}
    (hv : ⁅h, v⁆ = w • v) {n : ℕ} (hn : (D ^ n) v = 0) (k : ℕ) :
    (D ^ (n+k)) ((E ^ k) v) = 0 := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    simpa only [pow_succ' E, Module.End.mul_apply, Nat.add_assoc] using
      lower_raise_zero t (t.lie_h_pow_toEnd_e hv k) ih

/-- Grouped lowering is injective on a weight space up to its weight. -/
theorem grouped_lower_injective_at_weight (t : IsSl2Triple h e f) {v : M} {w n : ℕ}
    (hv : ⁅h, v⁆ = (w : K) • v) (hnw : n ≤ w) (hn : (D ^ n) v = 0)
    (he : ∃ k : ℕ, (E ^ k) v = 0) : v = 0 := by
  by_contra hne
  obtain ⟨k, hk, hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (E ^ k) v = 0) (by simpa using hne) he
  have top : t.HasPrimitiveVectorWith ((E ^ k) v) ((w + 2*k : ℕ) : K) :=
    { ne_zero := hk
      lie_h := by simpa using t.lie_h_pow_toEnd_e hv k
      lie_e := by simpa [pow_succ'] using hk' }
  exact top.pow_toEnd_f_ne_zero_of_eq_nat rfl (i := n+k) (by omega)
    (raised_lower_zero t hv hn k)

/-- At weight w every vector killed by D^(w+1) is a highest vector,
provided raising is locally nilpotent on the vector. -/
theorem critical_weight_raises_to_zero (t : IsSl2Triple h e f) {v : M} (w : ℕ)
    (hv : ⁅h, v⁆ = (w : K) • v) (hd : (D ^ (w+1)) v = 0)
    (he : ∃ k : ℕ, (E ^ k) v = 0) : E v = 0 := by
  have hz : (D ^ (w+1)) (E v) = 0 := by simpa [hd] using (raise_lower t hv w).symm
  have hw : ⁅h, E v⁆ = ((w+2 : ℕ) : K) • E v := by
    simpa using t.lie_h_pow_toEnd_e hv 1
  apply grouped_lower_injective_at_weight t hw (n := w+1) (by omega) hz
  obtain ⟨k, hk⟩ := he
  refine ⟨k, ?_⟩
  calc (E ^ k) (E v) = E ((E ^ k) v) := by
         rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
       _ = 0 := by rw [hk, map_zero]

/-- The lowering string of a highest vector of weight w terminates at w+1. -/
theorem highest_lower_pow_zero (t : IsSl2Triple h e f) {v : M} (w : ℕ)
    (hv : ⁅h, v⁆ = (w : K) • v) (he : E v = 0)
    (hd : ∃ n : ℕ, (D ^ n) v = 0) : (D ^ (w+1)) v = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have top : t.HasPrimitiveVectorWith v (w : K) := ⟨hv0, hv, he⟩
  obtain ⟨k, hk, hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (D ^ k) v = 0) (by simpa using hv0) hd
  have hc := top.lie_e_pow_succ_toEnd_f k
  rw [hk', lie_zero, eq_comm, smul_eq_zero_iff_left hk, mul_eq_zero] at hc
  have hw : (w : K) = k := sub_eq_zero.mp (hc.resolve_left (Nat.cast_add_one_ne_zero k))
  rwa [Nat.cast_inj.mp hw]

/-- At weight `w`, a lowering string of length `w+2` forces the second raising power to vanish. -/
theorem second_weight_raises_square_to_zero (t : IsSl2Triple h e f) {v : M} (w : ℕ)
    (hv : ⁅h, v⁆ = (w : K) • v) (hd : (D ^ (w+2)) v = 0)
    (he : ∃ k : ℕ, (E ^ k) v = 0) : (E ^ 2) v = 0 := by
  have hw : ⁅h, E v⁆ = ((w+2 : ℕ) : K) • E v := by
    simpa using t.lie_h_pow_toEnd_e hv 1
  have hz : (D ^ (w+3)) (E v) = 0 := by
    have hnext : (D ^ (w+3)) v = 0 := by
      rw [show w+3 = (w+2)+1 by omega, pow_succ', Module.End.mul_apply, hd, map_zero]
    have hh := raise_lower t hv (w+2)
    simpa [hd, hnext] using hh.symm
  change E (E v) = 0
  apply critical_weight_raises_to_zero t (w+2) hw hz
  obtain ⟨k,hk⟩ := he
  refine ⟨k, ?_⟩
  calc (E ^ k) (E v) = E ((E ^ k) v) := by
         rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
       _ = 0 := by rw [hk, map_zero]

/-- The second raising kernel is precisely the next lowering kernel when both
root operators are locally nilpotent. -/
theorem second_weight_kernel (t : IsSl2Triple h e f) {v : M} (w : ℕ)
    (hv : ⁅h, v⁆ = (w : K) • v)
    (he : ∃ k : ℕ, (E ^ k) v = 0)
    (hd : ∀ z : M, ∃ k : ℕ, (D ^ k) z = 0) :
    (D ^ (w+2)) v = 0 ↔ (E ^ 2) v = 0 := by
  refine ⟨fun h => second_weight_raises_square_to_zero t w hv h he, ?_⟩
  intro hE
  have hEv : E (E v) = 0 := by simpa [pow_two, Module.End.mul_apply] using hE
  have hweight : ⁅h, E v⁆ = ((w+2 : ℕ) : K) • E v := by
    simpa using t.lie_h_pow_toEnd_e hv 1
  have htop := highest_lower_pow_zero t (w+2) hweight hEv (hd (E v))
  let z := v - ((w+2 : K)⁻¹) • (D (E v))
  have hc : (w+2 : K) ≠ 0 := by exact_mod_cast (show w+2 ≠ 0 by omega)
  have hDE : E (D (E v)) = (w+2 : K) • E v := by
    have hh := raise_lower t hweight 0
    simp only [pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, zero_add,
      sub_zero, one_mul] at hh
    change E (D (E v)) = D (E (E v)) + ((w+2 : ℕ) : K) • E v at hh
    rw [hEv, map_zero, zero_add] at hh
    simpa using hh
  have hzE : E z = 0 := by
    change E (v - ((w+2 : K)⁻¹) • (D (E v))) = 0
    rw [map_sub, map_smul, hDE, smul_smul, inv_mul_cancel₀ hc, one_smul, sub_self]
  have hlowweight : ⁅h, D (E v)⁆ = (w : K) • D (E v) := by
    simpa using weight_lower t hweight 1
  have hzweight : ⁅h, z⁆ = (w : K) • z := by
    simp only [z, lie_sub, lie_smul, hv, hlowweight, smul_sub, smul_smul]
    module
  have hztop := highest_lower_pow_zero t w hzweight hzE (hd z)
  have hznext : (D ^ (w+2)) z = 0 := by
    rw [show w+2 = (w+1)+1 by omega, pow_succ', Module.End.mul_apply, hztop, map_zero]
  have hexp : (D ^ (w+2)) (D (E v)) = (D ^ (w+3)) (E v) := by
    rw [← Module.End.mul_apply, ← pow_succ]
  simpa only [z, map_sub, map_smul, hexp, htop, smul_zero, sub_zero] using hznext

omit [CharZero K] in
/-- Raising once preserves local raising nilpotence. -/
private theorem raising_nilpotent_successor {v : M}
    (he : ∃ k : ℕ, (E ^ k) v = 0) : ∃ k : ℕ, (E ^ k) (E v) = 0 := by
  obtain ⟨k,hk⟩ := he
  refine ⟨k, ?_⟩
  calc (E ^ k) (E v) = E ((E ^ k) v) := by
         rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
       _ = 0 := by rw [hk, map_zero]

/-- A weight-w vector in the kernel of D^(w+d) lies in the kernel of E^d. -/
theorem defect_weight_raises_pow_zero (t : IsSl2Triple h e f) (d w : ℕ) {v : M}
    (hv : ⁅h, v⁆ = (w : K) • v) (hd : (D ^ (w+d)) v = 0)
    (he : ∃ k : ℕ, (E ^ k) v = 0) : (E ^ d) v = 0 := by
  induction d generalizing w v with
  | zero =>
    simpa using grouped_lower_injective_at_weight t hv (n := w) le_rfl (by simpa using hd) he
  | succ d ih =>
    have hw : ⁅h, E v⁆ = ((w+2 : ℕ) : K) • E v := by
      simpa using t.lie_h_pow_toEnd_e hv 1
    have hD := lower_raise_zero t hv hd
    have hnew : (D ^ ((w+2)+d)) (E v) = 0 := by
      rw [show w+(d+1)+1 = (w+2)+d by omega] at hD
      exact hD
    have hh := ih (w+2) hw hnew (raising_nilpotent_successor he)
    simpa only [pow_succ, Module.End.mul_apply] using hh

/-- Recover one lowering step once the exponent is strictly beyond the weight. -/
private theorem lower_zero_of_raised_lower_zero (t : IsSl2Triple h e f) {v : M} {w n : ℕ}
    (hv : ⁅h, v⁆ = (w : K) • v) (hwn : w < n)
    (he : (D ^ (n+1)) (E v) = 0) (hd : ∃ k : ℕ, (D ^ k) v = 0) :
    (D ^ n) v = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  obtain ⟨k,hk,hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (D ^ k) v = 0) (by simpa using hv0) hd
  by_cases hkn : k < n
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n by omega)
    rw [hj, Nat.add_comm (k+1) j, pow_add, Module.End.mul_apply, hk', map_zero]
  · have hnkle : n+1 ≤ k+1 := by omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hnkle
    have hEk : (D ^ (k+1)) (E v) = 0 := by
      rw [hj, Nat.add_comm (n+1) j, pow_add, Module.End.mul_apply, he, map_zero]
    have hc := raise_lower t hv k
    rw [hk', lie_zero, hEk, zero_add, eq_comm, smul_eq_zero_iff_left hk,
      mul_eq_zero] at hc
    have hwk : (w : K) = k := sub_eq_zero.mp (hc.resolve_left (Nat.cast_add_one_ne_zero k))
    have : w = k := Nat.cast_inj.mp hwk
    omega

/-- General defect kernel for locally nilpotent sl₂ modules. -/
theorem weight_defect_kernel (t : IsSl2Triple h e f) (d w : ℕ) {v : M}
    (hv : ⁅h, v⁆ = (w : K) • v) (he : ∃ k : ℕ, (E ^ k) v = 0)
    (hd : ∀ z : M, ∃ k : ℕ, (D ^ k) z = 0) :
    (D ^ (w+d)) v = 0 ↔ (E ^ d) v = 0 := by
  refine ⟨fun h => defect_weight_raises_pow_zero t d w hv h he, ?_⟩
  intro hE
  induction d generalizing w v with
  | zero => simp only [pow_zero, Module.End.one_apply] at hE; simp [hE]
  | succ d ih =>
    have hw : ⁅h, E v⁆ = ((w+2 : ℕ) : K) • E v := by
      simpa using t.lie_h_pow_toEnd_e hv 1
    have hE' : (E^d) (E v) = 0 := by simpa only [pow_succ, Module.End.mul_apply] using hE
    have hh := ih (w+2) hw (raising_nilpotent_successor he) hE'
    apply lower_zero_of_raised_lower_zero t hv (by omega : w < w+(d+1)) _ (hd v)
    rw [show w+(d+1)+1 = (w+2)+d by omega]
    exact hh

end Foulkes
