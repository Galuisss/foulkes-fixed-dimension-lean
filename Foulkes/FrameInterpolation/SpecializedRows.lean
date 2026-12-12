module

public import Foulkes.FrameInterpolation.Prescribe
public import Foulkes.FrameInterpolation.ZCompletion

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι χ τ ζ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype χ] [DecidableEq χ]
variable [Fintype τ] [DecidableEq τ] [Fintype ζ]
variable {K : Type*} [Field K]
variable {m : ι → ℕ} {c l e : ℕ} {A : ι → τ → K}

/-- Coefficients of the prescribed powers of the (z), (v), and (y) variables in
the specialized product. The (z)-polynomial consists of the remaining powers and
the monomial used to complete them. -/
def specializedTopCoefficient (Z : MvPolynomial ζ K) (G : MvPolynomial ι K) : K :=
  let P : MvPolynomial ζ (Polynomial (MvPolynomial ι K)) :=
    C (specializationYV K m c e) *
      MvPolynomial.map (Polynomial.C.comp (C : K →+* MvPolynomial ι K)) Z *
      C (Polynomial.C G)
  ((P.coeff (exponent fun _ => e)).coeff e).coeff (exponent fun _ => e)

omit [DecidableEq ι] in
/-- Separating the variables in the special product gives the (z)-coefficient
times the top coefficient computed by the perfect pairing. -/
theorem specializedTopCoefficient_eq (he : 2 * c ≤ e) (hm : ∀ i, m i ≤ e)
    (Z : MvPolynomial ζ K) (G : MvPolynomial ι K) :
    specializedTopCoefficient (m := m) (c := c) (e := e) Z G =
      Z.coeff (exponent fun _ => e) *
        (frameWeight K m c * G).coeff (exponent m) := by
  let v := specializationYV K m c e
  let z := MvPolynomial.map (Polynomial.C.comp (C : K →+* MvPolynomial ι K)) Z
  let g := Polynomial.C G
  change (((C v * z * C g).coeff (exponent fun _ => e)).coeff e).coeff _ = _
  rw [mul_right_comm, ← map_mul, MvPolynomial.coeff_C_mul]
  unfold z
  rw [MvPolynomial.coeff_map]
  change (((v * g * Polynomial.C (C (Z.coeff (exponent fun _ => e)))).coeff e).coeff
    (exponent fun _ => e)) = _
  rw [Polynomial.coeff_mul_C, mul_comm, MvPolynomial.coeff_C_mul]
  rw [specializationYV_top he hm]

/-- The actual row coefficients in the specialized (y,v,z) product, with the (X)-index
and the per-row factorial normalization. -/
def specializedRowReadout (Z : MvPolynomial ζ K) (P : MvPolynomial (χ ⊕ ι) K) :
    RowIndex χ τ c l → K :=
  fun q => rowFactorial q.2 * specializedTopCoefficient (m := m) (c := c) (e := e) Z
    ((sumAlgEquiv K χ ι P).coeff (rowXExponent q.1) *
      columnSubstitution A (monomial (boxExponent q.2) 1))

omit [DecidableEq χ] [DecidableEq τ] [DecidableEq ι] in
theorem specializedRowReadout_eq (he : 2 * c ≤ e) (hm : ∀ i, m i ≤ e)
    (Z : MvPolynomial ζ K) (P : MvPolynomial (χ ⊕ ι) K) :
    specializedRowReadout (m := m) (c := c) (l := l) (e := e) (A := A) Z P =
      (Z.coeff (exponent fun _ => e)) • rowReadout m c l A P := by
  funext q
  unfold specializedRowReadout
  rw [specializedTopCoefficient_eq he hm, mul_left_comm]
  simp only [Pi.smul_apply, smul_eq_mul, rowReadout, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]

variable [Infinite K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The linear forms varying in the distinguished factor give spanning row readouts
in the full top-coefficient specialization. -/
theorem span_specializedRowReadout_eq_top (hl : c ≤ l) (hp : c + l < p)
    (he : 2 * c ≤ e) (hmodel : ∀ i, m i ≤ e) (hm : ∀ i, m i < p)
    (hsize : 2 * c ≤ ∑ i, m i) (hcong : (∑ i, m i) ≡ 2 * c [MOD p])
    (hspan : ∀ j ≤ c, ColumnsSpanAfter A m j)
    (Z : MvPolynomial ζ K) (hZ : Z.coeff (exponent fun _ => e) ≠ 0) :
    Submodule.span K (Set.range fun x : χ ⊕ ι → K =>
      specializedRowReadout (m := m) (c := c) (l := l) (e := e) (A := A) Z
        ((∑ i, x i • X i) ^ (c + l))) = ⊤ := by
  let S := Submodule.span K (Set.range fun x : χ ⊕ ι → K =>
    specializedRowReadout (m := m) (c := c) (l := l) (e := e) (A := A) Z
        ((∑ i, x i • X i) ^ (c + l)))
  have hS : Submodule.span K (Set.range fun x : χ ⊕ ι → K =>
      rowReadout m c l A ((∑ i, x i • X i) ^ (c + l))) ≤ S := by
    apply Submodule.span_le.2
    rintro _ ⟨x, rfl⟩
    let P : MvPolynomial (χ ⊕ ι) K := (∑ i, x i • X i) ^ (c + l)
    have hx : specializedRowReadout (m := m) (c := c) (l := l) (e := e) (A := A) Z P ∈ S :=
      Submodule.subset_span ⟨x, rfl⟩
    rw [specializedRowReadout_eq he hmodel] at hx
    have hh := S.smul_mem ((Z.coeff (exponent fun _ => e))⁻¹) hx
    change rowReadout m c l A P ∈ S
    simpa only [← mul_smul, inv_mul_cancel₀ hZ, one_smul] using hh
  rw [span_rowReadout_powers_eq_top hl hp hm hsize hcong hspan] at hS
  exact le_antisymm le_top hS

/-- The numerical capacities of the frame proposition suffice for a full-rank
specialization with the remaining (z)-powers and the prescribed (y,v) product. -/
theorem exists_specializedRowReadout_eq_top {a u h lo nz : ℕ}
    (hl : c ≤ l) (hC : c + l < e) (he : e = p - 1)
    (hlo : 0 < lo) (hmin : 2 * c ≤ u * lo)
    (hroom : e ≤ u * (e - (c + l) - lo))
    (hcols : h + (c - 1) / lo ≤ u) (hzslots : (a - 1 - u) * (c + l) ≤ nz * e) :
    ∃ m : Fin u → ℕ, ∃ x : Fin u → K, ∃ r : Fin nz →₀ ℕ,
      ∃ b : Fin (a - 1 - u) → Fin nz → K,
      (∀ i, lo ≤ m i ∧ m i ≤ e - (c + l)) ∧
      r.degree = nz * e - (a - 1 - u) * (c + l) ∧
      let Z := monomial r 1 * ∏ j, (∑ i, b j i • X i) ^ (c + l)
      Submodule.span K (Set.range fun v : χ ⊕ Fin u → K =>
        specializedRowReadout (m := m) (c := c) (l := l) (e := e)
          (A := fun i (k : Fin h) => x i ^ (k : ℕ)) Z
          ((∑ i, v i • X i) ^ (c + l))) = ⊤ := by
  have hp : c + l < p := by omega
  have hlohi : lo ≤ e - (c + l) := by
    by_contra! hn
    have hz : e - (c + l) - lo = 0 := by omega
    rw [hz, mul_zero] at hroom
    omega
  obtain ⟨m, hm, hsize, hcong⟩ :=
    exists_capacities (Fact.out : Nat.Prime p).pos hlohi hmin (he ▸ hroom)
  let x (i : Fin u) := Infinite.natEmbedding K i.val
  have hx : Function.Injective x := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  obtain ⟨r, hr, b, hz⟩ := exists_nonzero_completion (K := K) (m := fun _ : Fin nz => e)
    (k := a - 1 - u) hp (by simpa using hzslots)
  refine ⟨m, x, r, b, hm, by simpa using hr, ?_⟩
  apply span_specializedRowReadout_eq_top hl hp (by omega) (fun i => (hm i).2.trans (Nat.sub_le _ _))
     (fun i => lt_of_le_of_lt ((hm i).2.trans (Nat.sub_le _ _)) (by omega)) hsize hcong
     (fun j hj => columnsSpanAfter_vandermonde x hx (fun i => (hm i).1) hlo hj
       (by simpa using hcols)) _ hz

end Foulkes.FrameInterpolation
