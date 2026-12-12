import Foulkes.MarkedBinary.TensorDetWords

namespace Foulkes.MarkedBinary.DetDual
open Module Equiv
open scoped BigOperators Classical
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

theorem word_pure {ι M : Type} [AddCommGroup M] [Module K M] (b : Basis ι K M) :
    ∀ n (w : Fin n → ι), tensorWordBasis b n w = pureTensor n (b ∘ w) := by
  intro k
  induction k with
  | zero => intro w; simp [tensorWordBasis,pureTensor]
  | succ k ih =>
    intro w
    rw [tensorWordBasis_succ,ih,pureTensor]
    rfl

theorem pairing_word (w : DetWord n) (x : DetSpace K n) :
    detPairing K n (B K n w) x =
      Matrix.detRowAlternating (Fin.snoc (std K n ∘ w) x) := by
  rw [B,word_pure,detPairing,tensorPowerLift_pureTensor,MultilinearMap.curryRight_apply]
  rfl

theorem pairing_off (i j : Fin (n+2)) (hij : j ≠ i) :
    detPairing K n (B K n i.succAbove) (std K n j) = 0 := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij
  rw [pairing_word]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i:=k.castSucc) (j:=Fin.last _)
    (by simp [hk]) (Fin.castSucc_ne_last _)

theorem pairing_diag (K : Type) [Field K] (i : Fin (n+2)) :
    detPairing K n (B K n i.succAbove) (std K n i) ≠ 0 := by
  let u : Fin (n+2) → Fin (n+2) := Fin.snoc i.succAbove i
  have hu : Function.Injective u :=
    Fin.snoc_injective_of_injective Fin.succAbove_right_injective
      (by rintro ⟨k,hk⟩; exact Fin.succAbove_ne i k hk)
  let σ : Perm (Fin (n+2)) := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu)
  have h₁ : (std K n : Fin (n+2) → DetSpace K n) =
      (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) := by
    funext a b
    simp [std,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [pairing_word,← Fin.comp_snoc,h₁]
  change ((1 : Matrix (Fin (n+2)) (Fin (n+2)) K).submatrix σ id).det ≠ 0
  rw [Matrix.det_permute,Matrix.det_one,mul_one]
  rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]

theorem pairing_swap (w : DetWord n) (i : Fin n) (x : DetSpace K n) :
    detPairing K n (B K n (w ∘ adjacentPerm i)) x = -detPairing K n (B K n w) x := by
  rw [pairing_word,pairing_word]
  have hne : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  have he : Fin.snoc (std K n ∘ (w ∘ adjacentPerm i)) x =
      Fin.snoc (std K n ∘ w) x ∘ Equiv.swap i.castSucc.castSucc i.succ.castSucc := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [Function.comp_apply,Fin.snoc_last,Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
        (Fin.castSucc_ne_last _).symm]
    | cast j =>
      by_cases h₁ : j=i.castSucc
      · subst j; simp only [Function.comp_apply,Fin.snoc_castSucc,adjacentPerm,swap_apply_left]
      by_cases h₂ : j=i.succ
      · subst j; simp only [Function.comp_apply,Fin.snoc_castSucc,adjacentPerm,swap_apply_right]
      simp only [Function.comp_apply,Fin.snoc_castSucc,adjacentPerm,Equiv.swap_apply_of_ne_of_ne h₁ h₂,
        Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne h₁)
          ((Fin.castSucc_injective _).ne h₂)]
  rw [he]
  exact AlternatingMap.map_swap _ _ ((Fin.castSucc_injective _).ne hne)

theorem pairing_perm (w : DetWord n) (σ : Perm (Fin (n+1))) (x : DetSpace K n) :
    detPairing K n (B K n (w ∘ σ)) x = (σ.sign:ℤ) * detPairing K n (B K n w) x := by
  refine from_adjacent (P:=fun τ => ∀ v : DetWord n,
    detPairing K n (B K n (v ∘ τ)) x = (τ.sign:ℤ) * detPairing K n (B K n v) x)
    ?_ ?_ ?_ σ w
  · intro i v; rw [sign_adjacent]; simpa using pairing_swap v i x
  · intro v; simp
  · intro σ τ hσ hτ v
    rw [show v ∘ ⇑(σ*τ) = v ∘ σ ∘ τ from rfl,← Function.comp_assoc,hτ,hσ]
    simp [mul_assoc,mul_left_comm]

end
end Foulkes.MarkedBinary.DetDual
