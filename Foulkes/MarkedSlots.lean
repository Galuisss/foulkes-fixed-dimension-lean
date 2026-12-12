import Mathlib.Tactic

namespace Foulkes

variable {R : Type*} [Ring R]

/-- Passing a first-order operator through a power when its first commutator commutes. -/
private theorem commute_through_power (E A C : R)
    (hEA : E * A = A * E + C) (hCA : C * A = A * C) (n : ℕ) :
    E * A^(n+1) = A^(n+1) * E + (n+1 : ℕ) • (A^n * C) := by
  induction n with
  | zero => simpa using hEA
  | succ n ih =>
    calc E * A ^ (n+1+1) = (E * A^(n+1)) * A := by rw [pow_succ A (n+1), mul_assoc]
         _ = A^(n+1) * (E*A) + (n+1 : ℕ) • (A^n * (C*A)) := by
               rw [ih, add_mul, smul_mul_assoc, mul_assoc, mul_assoc]
         _ = A^(n+1+1)*E + (n+1+1 : ℕ) • (A^(n+1)*C) := by
               rw [hEA, hCA, mul_add, ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ]
               rw [succ_nsmul (A^(n+1)*C) (n+1)]
               abel

/-- If every Dᵢ commutes with A and with its commutator, the commutator of
E with their product commutes with A. -/
private theorem commute_product_commutator (E A : R) (ds : List R)
    (hd : ∀ D ∈ ds, Commute D A)
    (hc : ∀ D ∈ ds, Commute (E*D-D*E) A) :
    Commute (E*ds.prod - ds.prod*E) A := by
  induction ds with
  | nil => simp
  | cons D ds ih =>
    have hp : Commute ds.prod A := Commute.list_prod_left _ _ (fun d h => hd d (by simp [h]))
    have hsplit : E * (D * ds.prod) - (D * ds.prod) * E =
        (E*D-D*E)*ds.prod + D*(E*ds.prod - ds.prod*E) := by noncomm_ring
    rw [List.prod_cons, hsplit]
    exact ((hc D (by simp)).mul_left hp).add_left
      ((hd D (by simp)).mul_left (ih (fun d h => hd d (by simp [h]))
        (fun d h => hc d (by simp [h]))))

/-- Moving E past all marked shifts extracts one first-order shift per slot. -/
theorem extract_marked_shifts {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (E : Module.End K M) (ds : List (Module.End K M))
    (hd : ∀ D ∈ ds, Commute D ds.prod)
    (hc : ∀ D ∈ ds, Commute (E*D-D*E) ds.prod) (n : ℕ) (v : M) (hv : E v = 0) :
    E ((ds.prod ^ (n+1)) v) = (n+1 : ℕ) • (ds.prod ^ n) (E (ds.prod v)) := by
  let A := ds.prod
  let C := E*A - A*E
  have hCA := commute_product_commutator E A ds hd hc
  have hpow := commute_through_power E A C (by dsimp [C]; abel) hCA.eq n
  have hx := congrArg (fun P : Module.End K M => P v) hpow
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.sub_apply, hv, map_zero, sub_zero, zero_add, C] using hx

end Foulkes
