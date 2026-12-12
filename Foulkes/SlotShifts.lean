import Foulkes.BlockKernel
import Foulkes.MarkedSlots
import Foulkes.Upstream.ShiftHomogeneity

namespace Foulkes

open OAI.Problem346 OAI.Problem346.PolynomialWeights MvPolynomial

variable {B I : Type*} [DecidableEq B]
local notation "δ" => blockShift (κ := I) ℂ
local notation "P" => MvPolynomial (B × I) ℂ

theorem shift_bracket (a b c d : B) :
    ⁅δ a b, δ c d⁆ = (if d = a then δ c b else 0) - (if b = c then δ a d else 0) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨k,i⟩
  rw [Derivation.commutator_apply, Derivation.sub_apply]
  simp only [blockShift_X, apply_ite, map_zero]
  split_ifs <;> simp_all

theorem lin_bracket (a b c d : B) :
    (δ a b).toLinearMap * (δ c d).toLinearMap - (δ c d).toLinearMap * (δ a b).toLinearMap =
    (⁅δ a b, δ c d⁆).toLinearMap := rfl

theorem disjoint_shift_commute {a b c d : B} (hda : d ≠ a) (hbc : b ≠ c) :
    Commute (δ a b).toLinearMap (δ c d).toLinearMap := by
  apply sub_eq_zero.mp
  rw [lin_bracket, shift_bracket]
  simp [hda, hbc]

/-- Product of shifts Dᵢ = x·∂ᵥᵢ from the listed slots into x. -/
noncomputable def slotProduct (xs : List B) (x : B) : Module.End ℂ P :=
  (xs.map fun i => (δ i x).toLinearMap).prod

/-- The marked-slot commutator on actual coordinate polynomials. -/
theorem extract_slot_product (xs : List B) {x u : B}
    (hx : x ∉ xs) (hu : u ∉ xs) (f : P) (hf : δ x u f = 0) (n : ℕ) :
    δ x u ((slotProduct xs x ^ (n+1)) f) =
      (n+1 : ℕ) • (slotProduct xs x ^ n) (δ x u (slotProduct xs x f)) := by
  unfold slotProduct
  refine extract_marked_shifts (δ x u).toLinearMap (xs.map fun i => (δ i x).toLinearMap) ?_ ?_ n f hf
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    apply Commute.list_prod_right
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    exact disjoint_shift_commute (fun h => hx (h ▸ hi)) (fun h => hx (h ▸ hj))
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have hui : u ≠ i := fun h => hu (h ▸ hi)
    rw [lin_bracket, shift_bracket]
    simp only [ite_true, eq_self, hui, ite_false, sub_zero]
    apply Commute.list_prod_right
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    exact disjoint_shift_commute (fun h => hx (h ▸ hi)) (fun h => hu (h ▸ hj))

theorem slot_cons_pow (i : B) (xs : List B) {x : B} (hi : i ≠ x) (hx : x ∉ xs) (n : ℕ) :
    slotProduct (I := I) (i::xs) x ^ n = (δ i x).toLinearMap ^ n * slotProduct xs x ^ n := by
  change ((δ i x).toLinearMap * slotProduct xs x)^n = _
  apply Commute.mul_pow
  apply Commute.list_prod_right
  intro d hd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
  exact disjoint_shift_commute hi.symm (fun h => hx (h ▸ hj))

variable [Fintype B] [Fintype I]

omit [Fintype B] in
theorem slot_degree (xs : List B) {x : B} (hx : x ∉ xs)
    (k : B) {p : ℕ} {f : P} (hf : IsBlockHomogeneous k f p) (n : ℕ) :
    IsBlockHomogeneous k ((slotProduct xs x ^ n) f)
      (if k = x then p + xs.length*n else p - xs.count k*n) := by
  induction xs with
  | nil => simpa [slotProduct] using hf
  | cons i xs ih =>
    have hix : i ≠ x := fun h => hx (by simp [h])
    have hxx : x ∉ xs := fun h => hx (by simp [h])
    rw [slot_cons_pow i xs hix hxx, Module.End.mul_apply]
    have hprev := ih hxx
    by_cases hkx : k = x
    · subst k
      simp only [ite_true, eq_self] at hprev ⊢
      rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc]
      exact blockShift_pow_destination_homogeneous i x hix hprev n
    · simp only [hkx, ite_false] at hprev ⊢
      by_cases hik : i = k
      · subst i
        rw [List.count_cons_self, Nat.succ_mul, ← Nat.sub_sub]
        exact blockShift_pow_source_homogeneous k x hkx hprev n
      · rw [List.count_cons_of_ne hik]
        exact blockShift_pow_spectator_homogeneous i x k hik (Ne.symm hkx) hprev n

/-- Strip a power of the product by cancelling one entire slot at a time. -/
theorem cancel_slots [Nonempty I] (xs : List B) {x : B} (hx : x ∉ xs)
    (nd : xs.Nodup) (n p q : ℕ) (f : P)
    (hslots : ∀ i ∈ xs, IsBlockHomogeneous i f p)
    (hxdeg : IsBlockHomogeneous x f q) (hs : q + xs.length*n ≤ p)
    (hz : (slotProduct xs x ^ n) f = 0) : f = 0 := by
  induction xs with
  | nil => simpa [slotProduct] using hz
  | cons i xs ih =>
    have hix : i ≠ x := fun h => hx (by simp [h])
    have hxx : x ∉ xs := fun h => hx (by simp [h])
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp nd
    have hpi := slot_degree xs hxx i (hslots i (by simp)) n
    have hqx := slot_degree xs hxx x hxdeg n
    simp [hix, List.count_eq_zero_of_not_mem hi] at hpi
    simp at hqx
    rw [slot_cons_pow i xs hix hxx, Module.End.mul_apply] at hz
    simp only [List.length_cons, Nat.succ_mul] at hs
    have hrest := cancel_block_power hix hpi hqx (by omega) hz
    exact ih hxx hn (fun k hk => hslots k (by simp [hk])) (by omega) hrest

omit [Fintype B] in
theorem shift_of_source_degree_zero (x u : B) {f : P}
    (hx : IsBlockHomogeneous x f 0) : δ x u f = 0 := by
  rw [blockShift_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  suffices pderiv (x,i) f = 0 by rw [this, mul_zero]
  ext d
  rw [coeff_pderiv]
  change _ = 0
  apply mul_eq_zero_of_left
  by_contra hn
  have hw := hx hn
  simp [map_add, Finsupp.weight_single, blockWeight] at hw

/-- Extract the first-order equation at the general common-power boundary. -/
theorem critical_first_order [Nonempty I] {s n b : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n)
    (hb : b+1 = s*n) (xs : List B) (hlen : xs.length = s-1) (nd : xs.Nodup)
    {u x : B} (hux : u ≠ x) (hx : x ∉ xs) (hu : u ∉ xs) (f : P)
    (hxdeg : IsBlockHomogeneous x f 0) (huDeg : IsBlockHomogeneous u f b)
    (hslots : ∀ i ∈ xs, IsBlockHomogeneous i f b)
    (hk : ((δ u x).toLinearMap ^ n) ((slotProduct xs x ^ n) f) = 0) :
    δ x u (slotProduct xs x f) = 0 := by
  have h₁ := slot_degree xs hx u huDeg n
  have h₂ := slot_degree xs hx x hxdeg n
  simp [hux, List.count_eq_zero_of_not_mem hu] at h₁
  simp [hlen] at h₂
  have hweight : b = (s-1)*n + (n-1) := by
    have hs' : s-1+1 = s := by omega
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hE := (critical_block_kernel hux (by omega) h₁ h₂ hweight).mp hk
  have heq := extract_slot_product xs hx hu f (shift_of_source_degree_zero x u hxdeg) (n-1)
  rw [show n-1+1 = n by omega, hE] at heq
  have hz : (slotProduct xs x ^ (n-1)) (δ x u (slotProduct xs x f)) = 0 := by
    have hscalar : (n : ℂ) • (slotProduct xs x ^ (n-1))
        (δ x u (slotProduct xs x f)) = 0 := by
      simpa only [Nat.cast_smul_eq_nsmul] using heq.symm
    exact (smul_eq_zero.mp hscalar).resolve_left (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
  apply cancel_slots xs hx nd (n-1) (b-1) (s-1-1) _ _ _ _ hz
  · intro i hi
    have hix : i ≠ x := fun h => hx (h ▸ hi)
    have hiu : i ≠ u := fun h => hu (h ▸ hi)
    have hiDeg := slot_degree xs hx i (hslots i hi) 1
    simp [hix, List.count_eq_one_of_mem nd hi] at hiDeg
    exact blockShift_spectator_homogeneous x u i hix.symm hiu.symm hiDeg
  · have hd := slot_degree xs hx x hxdeg 1
    simp [hlen] at hd
    exact blockShift_source_homogeneous x u hux.symm hd
  · rw [hlen]
    have hs' : s-1-1+1 = s-1 := by omega
    have hn' : n-1+1 = n := by omega
    have heq : s-1-1+(s-1)*(n-1)+1 = (s-1)*n := by nlinarith
    omega

/-- Equation (1) implies equation (2) of the boundary proof. The r−1 listed
slots and the marked slot u all have column degree r²−1; x is auxiliary. -/
theorem boundary_first_order [Nonempty I] {r : ℕ} (hr : 2 ≤ r) (xs : List B)
    (hlen : xs.length = r-1) (nd : xs.Nodup) {u x : B} (hux : u ≠ x)
    (hx : x ∉ xs) (hu : u ∉ xs) (f : P)
    (hxdeg : IsBlockHomogeneous x f 0) (huDeg : IsBlockHomogeneous u f (r^2-1))
    (hslots : ∀ i ∈ xs, IsBlockHomogeneous i f (r^2-1))
    (hk : ((δ u x).toLinearMap ^ r) ((slotProduct xs x ^ r) f) = 0) :
    δ x u (slotProduct xs x f) = 0 := by
  have hpos : 1 ≤ r^2 := Nat.pow_pos (by omega)
  apply critical_first_order hr hr _ xs hlen nd hux hx hu f hxdeg huDeg hslots hk
  rw [← pow_two]
  omega

end Foulkes
