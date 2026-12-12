import Foulkes.MarkedBinary.LaurentCharts
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Foulkes.MarkedBinary.AffineCech

open MvPolynomial Matrix
open scoped BigOperators Classical

noncomputable section

variable {K V I J : Type*} [Field K] [IsAlgClosed K]
variable [Finite V] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def splittingIdeal (M : Matrix J I (MvPolynomial V K)) : Ideal (MvPolynomial V K) where
  carrier := {r | ∃ B : Matrix I J (MvPolynomial V K), B*M = r • 1}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro p q ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨A+B, by rw [Matrix.add_mul,hA,hB,add_smul]⟩
  smul_mem' := by
    rintro p q ⟨A,hA⟩
    exact ⟨p • A, by rw [Matrix.smul_mul,hA,smul_smul]; rfl⟩

omit [IsAlgClosed K] [Finite V] [DecidableEq J] in
private theorem det_mul_mem_splittingIdeal (M : Matrix J I (MvPolynomial V K))
    (B : Matrix I J (MvPolynomial V K)) : (B*M).det ∈ splittingIdeal M := by
  refine ⟨(B*M).adjugate * B,?_⟩
  rw [Matrix.mul_assoc, adjugate_mul]

/-- A matrix admitting a left inverse at all points where a coordinate is nonzero
admits a left inverse on the corresponding coordinate chart. -/
theorem exists_chart_leftInverse {n : ℕ} (t : Fin n → V) (v : V) (hv : v ∈ Set.range t)
    (M : Matrix J I (MvPolynomial V K))
    (hM : ∀ x : V → K, x v ≠ 0 → Function.Injective (M.map (aeval x)).toLin') :
    ∃ B : Matrix I J (ChartRing t K), B * M.map (inChart t) = 1 := by
  let L := splittingIdeal M
  have hx : X v ∈ vanishingIdeal K (zeroLocus K L) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simp only [aeval_X]
    by_contra h
    let A : Matrix J I K := M.map (aeval x)
    obtain ⟨g,hg⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hM x h))
    let B : Matrix I J K := g.toMatrix'
    have hBA : B*A = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
      exact hg
    let C₀ : Matrix I J (MvPolynomial V K) := B.map C
    have hd : (C₀*M).det ∈ L := det_mul_mem_splittingIdeal M C₀
    have hz := hx _ hd
    have he : C₀.map (aeval x) = B := by ext i j; simp [C₀, Matrix.map_apply]
    change (aeval x).toRingHom (C₀ * M).det = 0 at hz
    rw [RingHom.map_det] at hz
    change ((aeval x).toRingHom.mapMatrix (C₀ * M)).det = 0 at hz
    change ((C₀ * M).map (aeval x)).det = 0 at hz
    rw [Matrix.map_mul (f:=aeval x)] at hz
    change (C₀.map (aeval x) * A).det = 0 at hz
    rw [he, hBA, Matrix.det_one] at hz
    exact one_ne_zero hz
  rw [vanishingIdeal_zeroLocus_eq_radical] at hx
  obtain ⟨q,hq⟩ := hx
  obtain ⟨B,hB⟩ := hq
  let x : ChartRing t K := inChart t (X v)
  have hu : IsUnit (x^q) := (isUnit_inChart_X t v hv).pow q
  obtain ⟨u,hu⟩ := hu
  have hC : B.map (inChart t) * M.map (inChart t) = x^q • 1 := by
    rw [← Matrix.map_mul (f:=inChart t), hB]
    ext i j
    by_cases h : i = j <;> simp [x, smul_eq_mul, h]
  refine ⟨(↑u⁻¹ : ChartRing t K) • B.map (inChart t),?_⟩
  rw [Matrix.smul_mul,hC,smul_smul]
  change ((↑u⁻¹ : ChartRing t K) * x^q) • 1 = _
  rw [← hu, Units.inv_mul,one_smul]

end
end Foulkes.MarkedBinary.AffineCech
