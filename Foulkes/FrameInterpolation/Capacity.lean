module

public import Foulkes.FrameInterpolation.Blocks

@[expose] public section

open scoped BigOperators
open Finset

namespace Foulkes.FrameInterpolation

/-- Choose a total in the required congruence class, then distribute the excess
over the lower bound among the individual capacities. -/
theorem exists_capacities {u lo hi p target : ℕ} (hp : 0 < p) (hle : lo ≤ hi)
    (hmin : target ≤ u * lo) (hroom : p - 1 ≤ u * (hi - lo)) :
    ∃ m : Fin u → ℕ, (∀ i, lo ≤ m i ∧ m i ≤ hi) ∧
      target ≤ (∑ i, m i) ∧ (∑ i, m i) ≡ target [MOD p] := by
  let r := (target + p - (u * lo) % p) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hr' : r ≤ u * (hi - lo) := by omega
  let α : BoxDegree (fun _ : Fin u => hi - lo) 0 := ⟨fun _ => 0, by simp⟩
  obtain ⟨β, _⟩ := exists_boxExtension α (Nat.zero_le r) (by simpa using hr')
  let m := fun i : Fin u => lo + (β.val i : ℕ)
  have hsum : (∑ i, m i) = u * lo + r := by
    simp [m, sum_add_distrib, β.property]
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i
    have hcap : (β.val i : ℕ) ≤ hi - lo := Nat.le_of_lt_succ (β.val i).is_lt
    change lo ≤ lo + (β.val i : ℕ) ∧ lo + (β.val i : ℕ) ≤ hi
    omega
  · rw [hsum]
    omega
  · rw [hsum, ← ZMod.natCast_eq_natCast_iff]
    have hs : (u * lo) % p ≤ target + p := by
      have := Nat.mod_lt (u * lo) hp
      omega
    rw [Nat.cast_add, show (r : ZMod p) = (target + p - (u * lo) % p : ℕ) from
      ZMod.natCast_mod _ _, Nat.cast_sub hs, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod, add_comm _ (_ - _), sub_add_cancel]

end Foulkes.FrameInterpolation
