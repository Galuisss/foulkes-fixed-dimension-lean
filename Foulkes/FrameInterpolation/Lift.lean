module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open Matrix

namespace Foulkes.FrameInterpolation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {R k K : Type*} [CommRing R] [Field k] [Field K]

/-- A finite matrix already has full row rank over the smaller field if it has full
row rank after extension of scalars. -/
theorem mulVec_surjective_of_extension (A : Matrix ι κ k) (ιk : k →+* K)
    (h : Function.Surjective (A.map ιk).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 h
  apply LinearIndependent.mulVec_surjective
  apply Matrix.vecMul_injective_iff.1
  intro x y hxy
  have hxy' : (ιk ∘ x) ᵥ* A.map ιk = (ιk ∘ y) ᵥ* A.map ιk := by
    funext j
    rw [← ιk.map_vecMul, ← ιk.map_vecMul]
    exact congrArg (fun v : κ → k => ιk (v j)) hxy
  have hxym := congrArg (fun z => z ᵥ* B) hxy'
  change ((ιk ∘ x) ᵥ* A.map ιk) ᵥ* B =
    ((ιk ∘ y) ᵥ* A.map ιk) ᵥ* B at hxym
  simp only [vecMul_vecMul, hB, vecMul_one] at hxym
  exact funext fun i => ιk.injective (congrFun hxym i)

/-- Full row rank after reduction lifts to any field in which the coefficient ring
embeds. A lifted right inverse has product with determinant reducing to one. -/
theorem mulVec_surjective_of_reduction (A : Matrix ι κ R)
    (red : R →+* k) (hred : Function.Surjective red)
    (emb : R →+* K) (hemb : Function.Injective emb)
    (h : Function.Surjective (A.map red).mulVec) :
    Function.Surjective (A.map emb).mulVec := by
  classical
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 h
  let B₀ : Matrix κ ι R := fun j i => (hred (B j i)).choose
  have hB₀ : B₀.map red = B := by
    ext j i
    exact (hred (B j i)).choose_spec
  have hAB : (A * B₀).map red = 1 := by rw [Matrix.map_mul, hB₀, hB]
  have hdet : (A * B₀).det ≠ 0 := by
    intro hz
    have hdet' := red.map_det (A * B₀)
    change red (A * B₀).det = ((A * B₀).map red).det at hdet'
    rw [hz, map_zero, hAB, det_one] at hdet'
    exact zero_ne_one hdet'
  have hdetK : ((A * B₀).map emb).det ≠ 0 := by
    rw [← show emb (A * B₀).det = ((A * B₀).map emb).det from emb.map_det _]
    exact fun hh => hdet (hemb (hh.trans emb.map_zero.symm))
  have hsurj : Function.Surjective ((A * B₀).map emb).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdetK))
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨B₀.map emb *ᵥ x, ?_⟩
  rwa [mulVec_mulVec, ← Matrix.map_mul]

end Foulkes.FrameInterpolation
