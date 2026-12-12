import Foulkes.MarkedBinary.PairMarkerWronskian

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

/-- An equivariant tuple of bounded-degree root polynomials with cubic pair
differences is constant across the labels. -/
def CubicRootDifferenceRigidity : Prop :=
  ∀ {a b : ℕ}, a+2 ≤ b → ∀ g : Fin b → MvPolynomial (Fin b) ℂ,
    (∀ i k, (g i).degreeOf k ≤ a) →
    (∀ i j, (X i-X j)^3 ∣ g i-g j) →
    (∀ (σ : Equiv.Perm (Fin b)) i, rename σ (g i) = g (σ i)) →
    ∀ i j, g i=g j

private def fuseRoot {σ : Type*} (i j : σ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval (fun k => if k=i then X j else X k)

private theorem fuseRoot_sub_dvd {σ : Type*} (i j : σ) (P : MvPolynomial σ ℂ) :
    X i-X j ∣ P-fuseRoot i j P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [fuseRoot]
  | add P Q hP hQ =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P k hP =>
    have hk : X i-X j ∣ X k - fuseRoot i j (X k) := by
      by_cases h : k=i
      · simp [fuseRoot,h]
      · simp [fuseRoot,h]
    have he : P * X k - fuseRoot i j (P * X k) =
        P * (X k-fuseRoot i j (X k)) + (P-fuseRoot i j P)*fuseRoot i j (X k) := by
      rw [map_mul]
      ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hk _) (dvd_mul_of_dvd_left hP _)

private theorem fuseRoot_swap {σ : Type*} [DecidableEq σ] (i j : σ) (hne : i ≠ j) (P : MvPolynomial σ ℂ) :
    fuseRoot i j (rename (Equiv.swap i j) P) = fuseRoot i j P := by
  have he : (fuseRoot i j).comp (rename (Equiv.swap i j)) = fuseRoot i j := by
    ext k
    by_cases hi : k=i
    · subst k
      simp [fuseRoot,Ne.symm hne]
    · by_cases hj : k=j
      · subst k
        simp [fuseRoot,hi]
      · simp [fuseRoot,Equiv.swap_apply_of_ne_of_ne hi hj,hi]
  exact DFunLike.congr_fun he P

/-- A symmetric polynomial vanishing on the diagonal has a double diagonal
factor. -/
theorem square_difference_dvd_of_swap {σ : Type*} [DecidableEq σ] {i j : σ} (hne : i ≠ j)
    (P : MvPolynomial σ ℂ) (sym : rename (Equiv.swap i j) P = P)
    (diag : ∀ x : σ → ℂ, x i=x j → eval x P = 0) :
    (X i-X j)^2 ∣ P := by
  have hz : fuseRoot i j P=0 := by
    apply MvPolynomial.funext
    intro x
    have he : (eval x).comp (fuseRoot i j).toRingHom =
        eval (fun k => if k=i then x j else x k) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [fuseRoot]
      · intro k
        by_cases h : k=i <;> simp [fuseRoot,h]
    change ((eval x).comp (fuseRoot i j).toRingHom) P = _
    rw [he,map_zero]
    exact diag _ (by simp [Ne.symm hne])
  obtain ⟨Q,hQ⟩ : X i-X j ∣ P := by
    simpa [hz] using fuseRoot_sub_dvd i j P
  have hn : (X i-X j : MvPolynomial σ ℂ) ≠ 0 := by
    have h : (Finsupp.single i 1 : σ →₀ ℕ) ≠ Finsupp.single j 1 :=
      fun h => hne (Finsupp.single_left_injective (by decide : (1:ℕ)≠0) h)
    intro hh
    have he := congrArg (fun A : MvPolynomial σ ℂ => A.coeff (Finsupp.single i 1)) hh
    simp [X, coeff_monomial, h.symm] at he
  have hQ' := sym
  rw [hQ,map_mul,map_sub,rename_X,rename_X,Equiv.swap_apply_left,Equiv.swap_apply_right,
    show (X j-X i : MvPolynomial σ ℂ) = -(X i-X j) by ring,neg_mul,← mul_neg] at hQ'
  have hanti : rename (Equiv.swap i j) Q = -Q := by
    have hh := mul_left_cancel₀ hn hQ'
    linear_combination -hh
  have he := fuseRoot_swap i j hne Q
  rw [hanti,map_neg] at he
  have hzero : fuseRoot i j Q = 0 := by
    have hh : (2:ℂ) • fuseRoot i j Q = 0 := by
      rw [two_smul]
      linear_combination -he
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  obtain ⟨S,hS⟩ : X i-X j ∣ Q := by
    simpa [hzero] using fuseRoot_sub_dvd i j Q
  rw [hQ,hS,← mul_assoc,← pow_two]
  exact dvd_mul_right _ _

end
end Foulkes.MarkedBinary
