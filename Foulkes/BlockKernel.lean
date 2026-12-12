import Foulkes.CriticalWeight
import Foulkes.Upstream.BlockDerivation
import Foulkes.Upstream.BlockWeight
import Foulkes.Upstream.ShiftNilpotence

namespace Foulkes

open OAI.Problem346 OAI.Problem346.PolynomialWeights MvPolynomial

variable {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [Nonempty I]
local notation "shift" => blockShift (κ := I) ℂ

omit [Fintype B] [Fintype I] in
private theorem blockTriple {u x : B} (hux : u ≠ x) :
    IsSl2Triple (shift u u - shift x x) (shift x u) (shift u x) where
  h_ne_zero := by
    obtain ⟨i⟩ := ‹Nonempty I›
    intro hz
    have hX := congrArg (fun d : Derivation ℂ (MvPolynomial (B × I) ℂ) _ =>
      d (X (u,i))) hz
    simp [Derivation.sub_apply, hux, X_ne_zero] at hX
  lie_e_f := blockShift_commutator ℂ u x
  lie_h_e_nsmul := by
    rw [blockShift_weight_commutator ℂ u x hux]
    exact Nat.cast_smul_eq_nsmul ℂ 2 _
  lie_h_f_nsmul := by
    apply MvPolynomial.derivation_ext
    rintro ⟨k,i⟩
    by_cases hku : k = u <;> by_cases hkx : k = x <;>
      simp [Derivation.commutator_apply, Derivation.neg_apply,
        two_smul, sub_eq_add_neg, hku, hkx, hux, hux.symm]

omit [Fintype B] [Fintype I] [Nonempty I] in
private theorem shift_nil {u x : B} (hux : u ≠ x) (H : MvPolynomial (B × I) ℂ) :
    ∃ n : ℕ, ((shift u x).toLinearMap ^ n) H = 0 :=
  mvPolynomial_derivation_locally_nilpotent_of_square_zero_X _ (fun ⟨k,i⟩ =>
    blockShift_square_X ℂ u x k hux i) H

/-- Ordinary grouped cancellation, on the same concrete blocks as the critical kernel. -/
theorem cancel_block_power {u x : B} (hux : u ≠ x) {p q n : ℕ}
    {H : MvPolynomial (B × I) ℂ} (hu : IsBlockHomogeneous u H p)
    (hx : IsBlockHomogeneous x H q) (hbound : q + n ≤ p)
    (hd : ((shift u x).toLinearMap ^ n) H = 0) : H = 0 := by
  have hw := block_difference_nat_eigenvalue u x (shift u u) (shift x x)
    (fun k i => by by_cases hk : k = u <;> simp [hk])
    (fun k i => by by_cases hk : k = x <;> simp [hk]) (by omega : q ≤ p) hu hx
  exact grouped_lower_injective_at_weight (K := ℂ) (v := H) (blockTriple (I := I) hux)
    hw (by omega : n ≤ p-q) hd (shift_nil hux.symm H)

/-- At weight `n-1`, the kernel of `n` lowering shifts is the reverse-shift kernel. -/
theorem critical_block_kernel {u x : B} (hux : u ≠ x) {p q n : ℕ} (hn : 1 ≤ n)
    {H : MvPolynomial (B × I) ℂ}
    (hu : IsBlockHomogeneous u H p) (hx : IsBlockHomogeneous x H q)
    (hp : p = q + (n-1)) :
    ((shift u x).toLinearMap ^ n) H = 0 ↔ shift x u H = 0 := by
  have hw := block_difference_nat_eigenvalue u x (shift u u) (shift x x)
    (fun k i => by by_cases hk : k = u <;> simp [hk])
    (fun k i => by by_cases hk : k = x <;> simp [hk]) (by omega : q ≤ p) hu hx
  rw [show p-q = n-1 by omega] at hw
  have hsucc : n-1+1 = n := by omega
  constructor
  · intro h
    apply critical_weight_raises_to_zero (K := ℂ) (v := H) (blockTriple (I := I) hux)
      (n-1) hw _ (shift_nil hux.symm H)
    rwa [hsucc]
  · intro h
    have h' := highest_lower_pow_zero (K := ℂ) (v := H) (blockTriple (I := I) hux)
      (n-1) hw h (shift_nil hux H)
    rwa [hsucc] at h'

/-- At the degree immediately below the square bound, the last failed
injectivity step is precisely the kernel of the reverse, first-order shift. -/
theorem boundary_block_kernel {u x : B} (hux : u ≠ x) {r : ℕ} (hr : 2 ≤ r)
    {H : MvPolynomial (B × I) ℂ}
    (hu : IsBlockHomogeneous u H (r^2 - 1))
    (hx : IsBlockHomogeneous x H ((r-1)*r)) :
    ((shift u x).toLinearMap ^ r) H = 0 ↔ shift x u H = 0 := by
  have hab : r^2 - 1 = (r-1)*r + (r-1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, pow_two]
  exact critical_block_kernel hux (by omega) hu hx hab

/-- At weight `n−2`, the kernel of `n` lowering shifts is the reverse-shift
square kernel. This is the second boundary's concrete sl₂ step. -/
theorem second_block_kernel {u x : B} (hux : u ≠ x) {p q n : ℕ} (hn : 2 ≤ n)
    {H : MvPolynomial (B × I) ℂ}
    (hu : IsBlockHomogeneous u H p) (hx : IsBlockHomogeneous x H q)
    (hp : p = q + (n-2)) :
    ((shift u x).toLinearMap ^ n) H = 0 ↔
      ((shift x u).toLinearMap ^ 2) H = 0 := by
  have hw := block_difference_nat_eigenvalue u x (shift u u) (shift x x)
    (fun k i => by by_cases hk : k = u <;> simp [hk])
    (fun k i => by by_cases hk : k = x <;> simp [hk]) (by omega : q ≤ p) hu hx
  rw [show p-q = n-2 by omega] at hw
  have hh := second_weight_kernel (K := ℂ) (v := H) (blockTriple (I := I) hux)
    (n-2) hw (shift_nil hux.symm H) (fun z => shift_nil hux z)
  change ((shift u x).toLinearMap ^ (n-2+2)) H = 0 ↔
    ((shift x u).toLinearMap ^ 2) H = 0 at hh
  rwa [show n-2+2 = n by omega] at hh

/-- Concrete second-boundary weight at b=r²−2. -/
theorem second_boundary_block_kernel {u x : B} (hux : u ≠ x) {r : ℕ} (hr : 2 ≤ r)
    {H : MvPolynomial (B × I) ℂ}
    (hu : IsBlockHomogeneous u H (r^2 - 2))
    (hx : IsBlockHomogeneous x H ((r-1)*r)) :
    ((shift u x).toLinearMap ^ r) H = 0 ↔
      ((shift x u).toLinearMap ^ 2) H = 0 := by
  apply second_block_kernel hux hr hu hx
  have h₁ : r-1+1 = r := by omega
  have h₂ : r-2+2 = r := by omega
  have h₃ : r^2-2+2 = r^2 := Nat.sub_add_cancel (by nlinarith)
  nlinarith

end Foulkes
