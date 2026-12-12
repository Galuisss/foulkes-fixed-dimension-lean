import Foulkes.MarkedBinary.LaurentCharts
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Foulkes.MarkedBinary.AffineCech

open Finset MvPolynomial Matrix
open scoped BigOperators Classical
noncomputable section

section

variable {R I J L : Type*} [CommRing R] [Fintype I] [Fintype J] [Fintype L]
variable (A : Matrix J I R) (B : Matrix I L R)

/-- The endomorphisms null-homotopic at the middle term of a matrix complex. -/
private def nullHomotopic : Submodule R (Matrix I I R) where
  carrier := {P | ∃ H : Matrix L I R, ∃ G : Matrix I J R, B*H+G*A=P}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro P Q ⟨H,G,rfl⟩ ⟨H',G',rfl⟩
    exact ⟨H+H',G+G',by rw [Matrix.mul_add,Matrix.add_mul]; abel⟩
  smul_mem' := by
    rintro c P ⟨H,G,rfl⟩
    exact ⟨c • H,c • G,by rw [Matrix.mul_smul,Matrix.smul_mul,smul_add]⟩

private theorem nullHomotopic_mul {P Q : Matrix I I R} (hAB : A*B=0)
    (hP : P ∈ nullHomotopic A B) (hQ : Q ∈ nullHomotopic A B) :
    P*Q ∈ nullHomotopic A B := by
  obtain ⟨H,G,rfl⟩ := hP
  obtain ⟨H',G',rfl⟩ := hQ
  refine ⟨H*(B*H'+G'*A),G*(A*G'),?_⟩
  rw [Matrix.add_mul,Matrix.mul_assoc B H]
  congr 1
  rw [Matrix.mul_assoc G A, Matrix.mul_add, ← Matrix.mul_assoc A B H', hAB,
    Matrix.zero_mul,zero_add]
  simp only [Matrix.mul_assoc]

variable [DecidableEq I]

private theorem nullHomotopic_pow_succ {P : Matrix I I R} (hAB : A*B=0)
    (hP : P ∈ nullHomotopic A B) (d : ℕ) : P^(d+1) ∈ nullHomotopic A B := by
  induction d with
  | zero => simpa using hP
  | succ n ih =>
    rw [pow_succ]
    exact nullHomotopic_mul A B hAB ih hP

private def contractionIdeal : Ideal R where
  carrier := {r | r • (1 : Matrix I I R) ∈ nullHomotopic A B}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change (p+q) • (1 : Matrix I I R) ∈ nullHomotopic A B
    rw [add_smul]
    exact (nullHomotopic A B).add_mem hp hq
  smul_mem' := by
    intro c p hp
    change (c•p) • (1 : Matrix I I R) ∈ nullHomotopic A B
    rw [smul_assoc]
    exact (nullHomotopic A B).smul_mem c hp

private theorem det_mem_contractionIdeal {P : Matrix I I R} (hAB : A*B=0)
    (hP : P ∈ nullHomotopic A B) : P.det ∈ contractionIdeal A B := by
  have hsum :
      (∑ n ∈ Finset.range P.charpoly.natDegree, P.charpoly.coeff (n+1) • P^(n+1))
        ∈ nullHomotopic A B :=
    (nullHomotopic A B).sum_mem (fun n _ => (nullHomotopic A B).smul_mem _
      (nullHomotopic_pow_succ A B hAB hP n))
  have hz := P.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', pow_zero] at hz
  have h₀ : P.charpoly.coeff 0 • (1 : Matrix I I R) ∈ nullHomotopic A B := by
    rw [eq_neg_of_add_eq_zero_right hz]
    exact (nullHomotopic A B).neg_mem hsum
  change P.det • (1 : Matrix I I R) ∈ nullHomotopic A B
  rw [det_eq_sign_charpoly_coeff, mul_smul]
  exact (nullHomotopic A B).smul_mem _ h₀

end

variable {K V I J L : Type*} [Field K] [IsAlgClosed K]
variable [Finite V] [Fintype I] [Fintype J] [Fintype L] [DecidableEq I]

set_option maxHeartbeats 800000 in
/-- A polynomial matrix complex admitting a middle contraction on each
fiber where a coordinate is nonzero admits a contraction on that chart. -/
theorem exists_chart_contraction {n : ℕ} (t : Fin n → V) (v : V) (hv : v ∈ Set.range t)
    (A : Matrix J I (MvPolynomial V K)) (B : Matrix I L (MvPolynomial V K)) (hAB : A*B=0)
    (hp : ∀ x : V → K, x v ≠ 0 → ∃ H : Matrix L I K, ∃ G : Matrix I J K,
      B.map (aeval x)*H + G*A.map (aeval x) = 1) :
    ∃ H : Matrix L I (ChartRing t K), ∃ G : Matrix I J (ChartRing t K),
      B.map (inChart t)*H + G*A.map (inChart t) = 1 := by
  let S := contractionIdeal A B
  have hx : X v ∈ vanishingIdeal K (zeroLocus K S) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simp only [aeval_X]
    by_contra hn
    obtain ⟨H,G,hHG⟩ := hp x hn
    let P := B * H.map C + G.map C * A
    have hP : P ∈ nullHomotopic A B := ⟨H.map C,G.map C,rfl⟩
    have hmem : P.det ∈ S := det_mem_contractionIdeal A B (P:=P) hAB hP
    have hz := hx P.det hmem
    have h₁ : (H.map C).map (aeval x) = H := by ext i j; simp
    have h₂ : (G.map C).map (aeval x) = G := by ext i j; simp
    have h₃ : P.map (aeval x) = 1 := by
      change (B * H.map C + G.map C * A).map (aeval x) = 1
      rw [Matrix.map_add _ (map_add (aeval x)) _ _,Matrix.map_mul (f:=aeval x),
        Matrix.map_mul (f:=aeval x),h₁,h₂,hHG]
    change (aeval x).toRingHom P.det = 0 at hz
    rw [RingHom.map_det] at hz
    change (P.map (aeval x)).det = 0 at hz
    exact one_ne_zero (by simpa only [h₃,Matrix.det_one] using hz)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hx
  obtain ⟨q,hq⟩ := hx
  obtain ⟨H,G,hHG⟩ : ∃ H : Matrix L I (MvPolynomial V K),
      ∃ G : Matrix I J (MvPolynomial V K), B*H+G*A = X v ^ q • 1 := hq
  let x : ChartRing t K := inChart t (X v)
  have hu : IsUnit (x^q) := (isUnit_inChart_X t v hv).pow q
  obtain ⟨u,hu⟩ := hu
  have hC : B.map (inChart t)*H.map (inChart t) + G.map (inChart t)*A.map (inChart t) =
      x^q • 1 := by
    rw [← Matrix.map_mul (f:=inChart t), ← Matrix.map_mul (f:=inChart t),
      ← Matrix.map_add _ (map_add (inChart t)) _ _,hHG]
    ext i j
    by_cases h : i = j <;> simp [x,smul_eq_mul,h]
  refine ⟨(↑u⁻¹ : ChartRing t K) • H.map (inChart t), (↑u⁻¹ : ChartRing t K) • G.map (inChart t),?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,hC,smul_smul]
  change ((↑u⁻¹ : ChartRing t K) * x^q) • 1 = _
  rw [← hu, Units.inv_mul,one_smul]

end
end Foulkes.MarkedBinary.AffineCech
