import Foulkes.FixedDimension
import Foulkes.TailStability.Weights

namespace Foulkes.TailStability

noncomputable section
open scoped BigOperators
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

/-- Specialize the first letter to one and keep the tail letters. -/
def firstOne (r : ℕ) : MvPolynomial (Fin (r + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin r) ℤ :=
  MvPolynomial.aeval (Fin.cons 1 MvPolynomial.X)

@[simp] theorem firstOne_X_zero (r : ℕ) : firstOne r (X 0) = 1 := by
  simp [firstOne]

@[simp] theorem firstOne_X_succ {r : ℕ} (i : Fin r) : firstOne r (X i.succ) = X i := by
  simp [firstOne]

theorem firstOne_monomial {r : ℕ} (v : Fin (r + 1) → ℕ) (c : ℤ) :
    firstOne r (monomial (stripExponent v) c) =
      monomial (stripExponent (fun i => v i.succ)) c := by
  rw [firstOne, aeval_monomial, monomial_eq, Finsupp.prod_fintype, Finsupp.prod_fintype]
  · rw [Fin.prod_univ_succ]; simp
  · intro i; exact pow_zero _
  · intro i; exact pow_zero _

/-- In a homogeneous polynomial, specialization preserves a coefficient once
its tail and total degree have been specified. -/
theorem firstOne_coeff_of_isHomogeneous {r N : ℕ} {P : MvPolynomial (Fin (r + 1)) ℤ}
    (hP : P.IsHomogeneous N) (v : Fin (r + 1) → ℕ) (hv : ∑ i, v i = N) :
    (firstOne r P).coeff (stripExponent (fun i => v i.succ)) = P.coeff (stripExponent v) := by
  classical
  conv_lhs => rw [P.as_sum]
  simp only [map_sum]
  rw [coeff_sum]
  have hterm (d : Fin (r + 1) →₀ ℕ) (hd : d ∈ P.support) :
      (firstOne r (monomial d (P.coeff d))).coeff (stripExponent (fun i => v i.succ)) =
        if d = stripExponent v then P.coeff d else 0 := by
    have hd' : (∑ i, d i) = N := by
      have he := (hP.degree_eq_sum_deg_support hd).symm
      change d.sum (fun _ n => n) = N at he
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
    nth_rw 1 [← show stripExponent (fun i => d i) = d by ext i; simp]
    rw [firstOne_monomial, coeff_monomial]
    have hiff : (fun i : Fin r => d i.succ) = (fun i => v i.succ) ↔ d = stripExponent v := by
      refine ⟨fun h => ?_, fun h => by subst d; simp⟩
      have he := eq_of_tail_eq_of_sum_eq (congrFun h) (hd'.trans hv.symm)
      ext i
      exact (congrFun he i).trans (stripExponent_apply _ _).symm
    simp [hiff]
  rw [sum_congr rfl hterm]
  simp [eq_comm]

/-- The graded alphabet of all tail monomials of degree at most `d`. -/
abbrev FirstRowAlphabet (r d : ℕ) := Σ k : Fin (d + 1), InnerWeights r k

private def firstRowAlphabetEquiv (r d : ℕ) : InnerWeights (r + 1) d ≃ FirstRowAlphabet r d where
  toFun α := by
    let k := ∑ i : Fin r, α.val i.succ
    have h := (mem_piAntidiag.1 α.property).1
    rw [Fin.sum_univ_succ] at h
    exact ⟨⟨k, by dsimp [k]; omega⟩, ⟨fun i => α.val i.succ, mem_piAntidiag.2 ⟨rfl, by simp⟩⟩⟩
  invFun z := ⟨Fin.cons (d - z.1.val) z.2.val, by
    apply mem_piAntidiag.2
    refine ⟨?_, by simp⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [(mem_piAntidiag.1 z.2.property).1]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ z.1.isLt)⟩
  left_inv α := by
    apply Subtype.ext
    exact congrArg Subtype.val (innerTail_injective (funext fun _ => rfl))
  right_inv z := by
    obtain ⟨k, α⟩ := z
    have hk : (⟨∑ i, α.val i, by
      have h : (∑ i, α.val i) = k.val := (mem_piAntidiag.1 α.property).1
      rw [h]
      exact k.isLt⟩ :
        Fin (d + 1)) = k := Fin.ext (mem_piAntidiag.1 α.property).1
    apply Sigma.ext hk
    have hs : (∑ i, α.val i) = k.val := (mem_piAntidiag.1 α.property).1
    apply (Subtype.heq_iff_coe_eq (fun x => by
      change x ∈ univ.piAntidiag (∑ i, α.val i) ↔ x ∈ univ.piAntidiag k.val
      rw [hs])).2
    rfl

/-- The plethysm `h_n[1+h_1+⋯+h_d]`, expressed on its monomial alphabet. -/
def firstRowPlethysm (r d n : ℕ) : MvPolynomial (Fin r) ℤ :=
  completeWeight (fun z : FirstRowAlphabet r d => innerWeight r z.1 z.2) n

theorem firstOne_plethysmWeight (r d n : ℕ) :
    firstOne r (plethysmWeight (r + 1) d n) = firstRowPlethysm r d n := by
  unfold plethysmWeight firstRowPlethysm
  change (firstOne r).toRingHom _ = _
  rw [completeWeight_map, ← completeWeight_equiv (firstRowAlphabetEquiv r d)]
  congr 1
  funext α
  exact firstOne_monomial _ _

private theorem descending_det {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) :
    (Matrix.of fun i j : Fin r => x j ^ weightStaircase r i).det =
      ∏ i, ∏ j ∈ Ioi i, (x i - x j) := by
  let Y := Matrix.vandermonde (fun i => x (Fin.rev i))
  have hY : (Matrix.of fun i j : Fin r => x j ^ weightStaircase r i) =
      Y.transpose.submatrix Fin.revPerm Fin.revPerm := by
    ext i j : 1
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Y,
      Matrix.vandermonde_apply, Fin.revPerm_apply, Fin.rev_rev]
    rw [Fin.val_rev]
    congr 1
    simp [weightStaircase, Nat.sub_sub, Nat.add_comm]
  rw [hY, Matrix.det_submatrix_equiv_self, Matrix.det_transpose, Matrix.det_vandermonde]
  calc
    _ = ∏ j : Fin r, ∏ i ∈ Iio j, (x (Fin.rev j) - x (Fin.rev i)) :=
      prod_comm' (by simp)
    _ = _ := by
      rw [← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin r))
        (fun i => ∏ j ∈ Ioi i, (x i - x j))]
      apply prod_congr rfl
      intro j _
      apply prod_bij (fun i _ => Fin.rev i)
      · intro i hi
        simpa using hi
      · intro i _ k _ hik
        exact Fin.rev_injective hik
      · intro i hi
        refine ⟨Fin.rev i, ?_, Fin.rev_rev i⟩
        have hi' : j.rev < i := mem_Ioi.1 hi
        exact mem_Iio.2 (by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hi')
      · intro i _; rfl

/-- The Weyl factors involving the first letter become `1 - X i`. -/
theorem firstOne_staircase (r : ℕ) :
    firstOne r (stripAlternant (weightStaircase (r + 1))) =
      (∏ i : Fin r, (1 - X i)) * stripAlternant (weightStaircase r) := by
  rw [stripAlternant_eq_det, stripAlternant_eq_det]
  change (firstOne r).toRingHom _ = _
  rw [RingHom.map_det]
  have h : (firstOne r).toRingHom.mapMatrix
      (Matrix.of fun k j : Fin (r + 1) => (X j : MvPolynomial _ ℤ) ^ weightStaircase (r + 1) k) =
      Matrix.of (fun k j : Fin (r + 1) => Fin.cons (1 : MvPolynomial (Fin r) ℤ) X j ^
        weightStaircase (r + 1) k) := by
    ext k j : 1
    simp [firstOne]
  rw [h, descending_det, descending_det, Fin.prod_univ_succ]
  simp only [Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, Fin.cons_zero, Fin.cons_succ]

/-- First-row Weyl extraction at fixed total size. The shifted tail extraction
is the Schur coefficient in the formula with the first letter set to one. -/
theorem schurMultiplicity_firstRow {r d n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hsize : ∑ i, lam i = n * d) :
    schurMultiplicity n d lam =
      ((∏ i : Fin r, (1 - X i)) * firstRowPlethysm r d n *
        stripAlternant (weightStaircase r)).coeff
          (stripExponent (fun i => lam i.succ + weightStaircase r i)) := by
  let δ := weightStaircase (r + 1)
  let v : Fin (r + 1) → ℕ := fun i => lam i + δ i
  have hv : ∑ i, v i = d * n + ∑ i, δ i := by
    simp only [v, sum_add_distrib, hsize, Nat.mul_comm n d]
  have hs (i : Fin r) : v i.succ = lam i.succ + weightStaircase r i := by
    simp only [v, δ, weightStaircase, Fin.val_succ]
    omega
  have h := firstOne_coeff_of_isHomogeneous
    ((plethysmWeight_isHomogeneous (r + 1) d n).mul (stripAlternant_isHomogeneous δ)) v hv
  rw [map_mul, firstOne_plethysmWeight] at h
  change (_ * firstOne r (stripAlternant (weightStaircase (r + 1)))).coeff _ = _ at h
  rw [firstOne_staircase] at h
  simp_rw [hs] at h
  exact h.symm.trans (by rw [mul_left_comm, mul_assoc])

end
end Foulkes.TailStability
