/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Adapted for Lean 4.35 by the Foulkes project. Extracted the matrix lemmas used in Gaussian integration and dropped triangularity.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.InnerProductSpace.Positive

open Unitary
open scoped ComplexOrder Matrix InnerProductSpace

noncomputable section
namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [LinearOrder n]
  [LocallyFiniteOrderBot n] [Fintype n] {S : Matrix n n 𝕜} (hS : S.PosDef)

/-- The diagonal entries in Mathlib's LDL decomposition of a positive-definite matrix are
positive. -/
theorem _root_.LDL.diagEntries_pos (i : n) : 0 < LDL.diagEntries hS i := by
  have hdiag : (LDL.diag hS).PosDef := by
    rw [LDL.diag_eq_lowerInv_conj]
    exact hS.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_of_invertible (LDL.lowerInv hS))
  simpa [LDL.diag] using hdiag.diag_pos (i := i)

end TauCeti

namespace Matrix.PosDef

variable {𝕜 n : Type*} [RCLike 𝕜] [LinearOrder n] [Fintype n] {S : Matrix n n 𝕜}

theorem exists_normalizing_congruence (hS : S.PosDef) :
    ∃ P : Matrix n n 𝕜, Pᴴ * S * P = 1 := by
  -- Mathlib's `LDL` decomposition is stated for a `LocallyFiniteOrderBot` index type. Every finite
  -- linear order is one, and the conclusion does not depend on the choice of instance.
  let : LocallyFiniteOrderBot n :=
    LocallyFiniteOrderBot.ofIic n (fun a => Finset.univ.filter (· ≤ a)) (by simp)
  have hd : ∀ i, ∃ x : ℝ, 0 < x ∧ (x : 𝕜) = LDL.diagEntries hS i := fun i =>
    RCLike.pos_iff_exists_ofReal.1 (LDL.diagEntries_pos hS i)
  choose x hx hxd using hd
  -- `c = D^{-1/2}`, so that `cᴴ D c = 1`
  set c : n → 𝕜 := fun i => ((Real.sqrt (x i))⁻¹ : ℝ)
  have hc : ∀ i, star (c i) * LDL.diagEntries hS i * c i = 1 := fun i => by
    have h : (Real.sqrt (x i))⁻¹ * x i * (Real.sqrt (x i))⁻¹ = 1 := by
      have h0 := (Real.sqrt_pos.2 (hx i)).ne'
      field_simp
      exact (Real.sq_sqrt (hx i).le).symm
    rw [← hxd i]
    simp only [c, RCLike.star_def, RCLike.conj_ofReal]
    exact_mod_cast h
  refine ⟨(LDL.lowerInv hS)ᴴ * diagonal c, ?_⟩
  · calc ((LDL.lowerInv hS)ᴴ * diagonal c)ᴴ * S * ((LDL.lowerInv hS)ᴴ * diagonal c)
        = (diagonal c)ᴴ * (LDL.lowerInv hS * S * (LDL.lowerInv hS)ᴴ) * diagonal c := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
          rw [← LDL.diag_eq_lowerInv_conj, LDL.diag, diagonal_conjTranspose,
            diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
          exact congrArg diagonal (funext hc)

end Matrix.PosDef

namespace Matrix.IsSymm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Orthogonal diagonalization.** A real symmetric matrix is `O * diagonal d * O⁻¹` for an
invertible `O` with `O⁻¹ = Oᵀ`; one can take for `O` the eigenvector unitary and for `d` the
eigenvalues. -/
theorem exists_orthogonal_diagonal {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    ∃ (O : GL ι ℝ) (d : ι → ℝ), ((O⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) = (O : Matrix ι ι ℝ)ᵀ ∧
      X = O * diagonal d * ((O⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) := by
  have hH : X.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hX
  have hstar : star (hH.eigenvectorUnitary : Matrix ι ι ℝ) =
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ :=
    conjTranspose_eq_transpose_of_trivial _
  refine ⟨⟨hH.eigenvectorUnitary, (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ,
    hstar ▸ Unitary.coe_mul_star_self _, hstar ▸ Unitary.coe_star_mul_self _⟩,
    hH.eigenvalues, rfl, ?_⟩
  conv_lhs => rw [hH.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, hstar]

end Matrix.IsSymm

namespace Matrix.PosDef

/-- Simultaneous diagonalization of a real positive-definite matrix `A` and a real Hermitian
(symmetric) matrix `C`: there exist an invertible matrix `P : GL ι ℝ` and a vector `lam` (the
generalized eigenvalues of `C` relative to `A`) such that `Pᵀ * A * P = 1` and
`Pᵀ * C * P = Matrix.diagonal lam`. -/
theorem exists_simultaneous_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.IsHermitian) :
    ∃ (P : GL ι ℝ) (lam : ι → ℝ),
      (P : Matrix ι ι ℝ)ᵀ * A * (P : Matrix ι ι ℝ) = 1 ∧
      (P : Matrix ι ι ℝ)ᵀ * C * (P : Matrix ι ι ℝ) = Matrix.diagonal lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let lo : LinearOrder ι := LinearOrder.lift' e.symm e.symm.injective
  obtain ⟨P₁, hP₁_lo⟩ := letI := lo; hA.exists_normalizing_congruence
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hP₁_lo
  -- The LDL lemma's `1` uses the `DecidableEq ι` derived from `lo`, not the ambient instance;
  -- the two instances agree since `DecidableEq ι` is a subsingleton.
  have hP₁ : P₁ᵀ * A * P₁ = 1 := by convert hP₁_lo
  let uP₁ : GL ι ℝ := ⟨P₁, P₁ᵀ * A, mul_eq_one_comm.mp hP₁, hP₁⟩
  set M := P₁ᵀ * C * P₁
  have hM : M.IsHermitian := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul P₁ hC
  have hMS : M.IsSymm := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hM
    exact hM
  obtain ⟨O, lam, hO_inv, hM_diag⟩ := hMS.exists_orthogonal_diagonal
  have hOL : (O : Matrix ι ι ℝ)ᵀ * (O : Matrix ι ι ℝ) = 1 := by
    rw [← hO_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hOL_mul (X : Matrix ι ι ℝ) : (O : Matrix ι ι ℝ)ᵀ * ((O : Matrix ι ι ℝ) * X) = X := by
    rw [← Matrix.mul_assoc, hOL, Matrix.one_mul]
  have hP₁_mul (X : Matrix ι ι ℝ) : P₁ᵀ * (A * (P₁ * X)) = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP₁, Matrix.one_mul]
  have hM_mul (X : Matrix ι ι ℝ) : P₁ᵀ * (C * (P₁ * X)) = M * X := by
    simp only [M, Matrix.mul_assoc]
  refine ⟨uP₁ * O, lam, ?_, ?_⟩
  · simp [Units.val_mul, uP₁, Matrix.transpose_mul, Matrix.mul_assoc, hP₁_mul, hOL]
  · simp [Units.val_mul, uP₁, Matrix.transpose_mul, Matrix.mul_assoc, hM_mul, hM_diag, hO_inv,
      hOL_mul, hOL]

end Matrix.PosDef

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

variable [RCLike 𝕜]

/-- The form `star v ⬝ᵥ diagonal d *ᵥ v` is the weighted sum of the squared moduli of the
coordinates of `v`. -/
theorem star_dotProduct_diagonal_mulVec (d v : n → 𝕜) :
    star v ⬝ᵥ diagonal d *ᵥ v = ∑ i, d i * ((‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul]; norm_cast

end Matrix

open Matrix

theorem Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec {k l α : Type*} [Fintype k]
    [Fintype l] [NonUnitalSemiring α] [StarRing α] (A : Matrix k l α) (M : Matrix k k α)
    (x y : l → α) : star x ⬝ᵥ (Aᴴ * M * A) *ᵥ y = star (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]

end
