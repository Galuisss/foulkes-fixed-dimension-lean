import Foulkes.FormShifts

namespace Foulkes

open OAI.Problem346 OAI.Problem346.SecondTransfer OAI.Problem346.PolynomialWeights
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev ProductDetection (V : Type*) [AddCommGroup V] [Module ℂ V] (a b : ℕ) :=
  ∀ T : SymmetricMultilinearForm a b V, IsSymmetricMultilinearForm a b V T →
    (∀ y : Fin b → V, T (fun _ => symMonomial b V y) = 0) → T = 0

/-- Almost all of the initial mixed-shift argument uses only the lower-arity
detection theorem, with no bound on the final polarization step. -/
theorem mixed_of_detection {r m : ℕ} (hr : 0 < r) (low : ProductDetection V r m)
    (T : SymmetricMultilinearForm (r+1) (r+m) V) (sym : IsSymmetricMultilinearForm _ _ V T)
    (diag : ∀ y, T (fun _ => symMonomial (r+m) V y) = 0)
    {I : Type*} [Fintype I] (e : I → V) :
    (slotProduct (movingSlots (List.finRange r)) none ^ r) (formPolynomial T e (fun _ => 0)) = 0 := by
  have hend := terminal_polynomial_zero r m T e (by
    intro x t Q
    have he := low (lowerProductForm r m T x t) (lowerProductForm_symmetric r m T sym x t)
      (lowerProductForm_diagonal_zero r m hr T sym diag x t)
    exact DFunLike.congr_fun he Q)
  obtain ⟨c, _, hc⟩ := mixed_shift_polynomial T e (List.finRange r) (List.nodup_finRange _) r (by omega)
  rw [hc, show rowCounts (List.finRange r) r = fun _ => r by funext i; simp [rowCounts, List.mem_finRange]]
  change _ • multilinearPolynomial (flattenedSymmetricForm T) e (label _) = 0
  rw [hend, smul_zero]

omit [FiniteDimensional ℂ V] in
private theorem zero_of_trivial_space {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Subsingleton V)
    (T : SymmetricMultilinearForm a b V) : T = 0 := by
  let _ := h
  apply symmetricMultilinearForm_eq_zero_of_pure_powers
  intro v
  apply T.map_coord_zero (i := ⟨0,ha⟩)
  apply Subtype.ext
  simp [symMonomial, symMonomialRaw, Subsingleton.elim (v ⟨0,ha⟩) 0, Finset.prod_const, zero_pow hb.ne']

theorem moving_nodup {r : ℕ} (xs : List (Fin r)) (h : xs.Nodup) : (movingSlots xs).Nodup :=
  h.map (fun _ _ he => Fin.succ_injective _ (Option.some.inj he))

/-- Sra's square-bound diagonal detection, used at arity a−1 in the critical proof. -/
theorem square_product_detection {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (bound : (a-1)^2 ≤ b) : ProductDetection V a b := by
  induction a generalizing b with
  | zero => omega
  | succ r ih =>
    intro T hT hd
    by_cases hr : r = 0
    · subst r; exact vanishing_on_products_one V b T hd
    have hrb : r ≤ b := by simp only [Nat.add_one_sub_one] at bound; nlinarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrb
    have low : ProductDetection V r m := by
      by_cases h₁ : r = 1
      · subst r; intro S _ h; exact vanishing_on_products_one V m S h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ r)
      simp only [Nat.add_one_sub_one] at bound
      apply ih (b := m) (by omega) (by nlinarith)
      have : 2+j-1 = j+1 := by omega
      rw [this]; nlinarith
    rcases subsingleton_or_nontrivial V with h | h
    · exact zero_of_trivial_space (by omega) (by omega) h T
    let e := Module.finBasis ℂ V
    let _ : Nonempty (Fin (Module.finrank ℂ V)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
    have hz := mixed_of_detection (by omega) low T hT hd e
    apply symmetricMultilinearForm_eq_zero_of_pure_powers
    apply independent_powers_zero_of_initial_polynomial_zero T e
    apply cancel_slots (movingSlots (List.finRange r)) (x := none) (by simp [movingSlots])
      (moving_nodup _ (List.nodup_finRange _)) r (r+m) 0 (formPolynomial T e _) _ _ _ hz
    · intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      simpa using initial_degree T e (some i.succ)
    · simpa using initial_degree T e none
    · simpa [movingSlots, pow_two] using bound

/-- Every canonical annihilator at b=r²−1 satisfies the mixed equation (1). -/
theorem critical_mixed_of_diagonal {r b : ℕ} (hr : 2 ≤ r) (hb : b = r^2-1)
    (T : SymmetricMultilinearForm (r+1) b V) (sym : IsSymmetricMultilinearForm _ _ V T)
    (diag : ∀ y, T (fun _ => symMonomial b V y) = 0) {I : Type*} [Fintype I] (e : I → V) :
    (slotProduct (movingSlots (List.finRange r)) none ^ r) (formPolynomial T e (fun _ => 0)) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hrb : 2+j ≤ b := by
    have h : 2+j+1 ≤ (2+j)^2 := by nlinarith
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrb
  have hpos : 1 ≤ (2+j)^2 := by nlinarith
  have heq : 2+j+m+1 = (2+j)^2 := by omega
  apply mixed_of_detection (by omega) _ T sym diag e
  apply square_product_detection (by omega) (by nlinarith)
  rw [show 2+j-1 = j+1 by omega]; nlinarith

end
end Foulkes
