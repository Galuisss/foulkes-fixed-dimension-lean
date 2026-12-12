module

public import Foulkes.FrameInterpolation.Weight

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K]
variable {m : ι → ℕ} {c j p : ℕ}

def boxExponent (α : BoxDegree m c) : ι →₀ ℕ :=
  exponent fun i => (α.val i : ℕ)

omit [DecidableEq ι] in
@[simp] theorem boxExponent_apply (α : BoxDegree m c) (i : ι) :
    boxExponent α i = α.val i := rfl

omit [DecidableEq ι] in
theorem boxExponent_injective : Function.Injective (boxExponent (m := m) (c := c)) :=
  fun _ _ h => Subtype.ext (funext fun i =>
    Fin.ext (congrArg (fun d : ι →₀ ℕ => d i) h))

omit [DecidableEq ι] in
@[simp] theorem degree_boxExponent (α : BoxDegree m c) : (boxExponent α).degree = c := by
  rw [Finsupp.degree_eq_sum]
  exact α.property

/-- Extract the degree-`c` coefficients that survive truncation at the box bounds. -/
def boxCoefficients (m : ι → ℕ) (c : ℕ) (G : MvPolynomial ι K) : BoxDegree m c → K :=
  fun α => G.coeff (boxExponent α)

def boxPolynomial (g : BoxDegree m c → K) : MvPolynomial ι K :=
  ∑ β, monomial (boxExponent β) (g β)

@[simp] theorem coeff_boxPolynomial (g : BoxDegree m c → K) (α : BoxDegree m c) :
    (boxPolynomial g).coeff (boxExponent α) = g α := by
  classical
  simp only [boxPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    boxExponent_injective.eq_iff]
  rw [sum_eq_single α]
  · simp
  · intro β _ hβ
    simp [hβ]
  · simp

theorem boxPolynomial_isHomogeneous (g : BoxDegree m c → K) :
    (boxPolynomial g).IsHomogeneous c := by
  apply IsHomogeneous.sum
  intro β _
  exact isHomogeneous_monomial _ (degree_boxExponent β)

theorem coeff_boxPolynomial_boxCoefficients {G : MvPolynomial ι K}
    (hG : G.IsHomogeneous c) {d : ι →₀ ℕ} (hd : d ≤ exponent m) :
    (boxPolynomial (boxCoefficients m c G)).coeff d = G.coeff d := by
  by_cases hdeg : d.degree = c
  · let α : BoxDegree m c := ⟨fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩,
      (Finsupp.degree_eq_sum d).symm.trans hdeg⟩
    have hindex : boxExponent α = d := by ext i; rfl
    rw [← hindex, coeff_boxPolynomial]
    rfl
  · rw [(boxPolynomial_isHomogeneous _).coeff_eq_zero hdeg, hG.coeff_eq_zero hdeg]

theorem coeff_mul_boxPolynomial_boxCoefficients (F : MvPolynomial ι K)
    {G : MvPolynomial ι K} (hG : G.IsHomogeneous c) :
    (F * boxPolynomial (boxCoefficients m c G)).coeff (exponent m) =
      (F * G).coeff (exponent m) := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply sum_congr rfl
  intro d hd
  congr 1
  have hadd := Finset.mem_antidiagonal.1 hd
  exact coeff_boxPolynomial_boxCoefficients hG (hadd ▸ le_add_self (a := d.2) (b := d.1))

theorem boxPairing_mulVec_eq_coeff (α : BoxDegree m c) {G : MvPolynomial ι K}
    (hG : G.IsHomogeneous c) :
    ((boxPairing K).mulVec (boxCoefficients m c G)) α =
      (frameWeight K m c * monomial (boxExponent α) 1 * G).coeff (exponent m) := by
  rw [← coeff_mul_boxPolynomial_boxCoefficients _ hG]
  simp only [Matrix.mulVec, dotProduct, boxPolynomial, Finset.mul_sum, MvPolynomial.coeff_sum]
  apply sum_congr rfl
  intro β _
  rw [boxPairing_eq_coeff]
  change _ = (_ * monomial (boxExponent β) (boxCoefficients m c G β)).coeff _
  have hm (r : K) : monomial (boxExponent β) r = C r * monomial (boxExponent β) 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hm (boxCoefficients m c G β), mul_left_comm, MvPolynomial.coeff_C_mul, mul_comm]
  rfl

variable [Fact p.Prime] [CharP K p]

/-- Pairing against degree `2*c-j` separates any homogeneous polynomial with a surviving
degree-`j` coefficient. -/
theorem exists_topCoefficient_ne_zero (hc : c < p) (hm : ∀ i, m i < p)
    (hsize : 2 * c ≤ ∑ i, m i) (hcong : (∑ i, m i) ≡ 2 * c [MOD p]) (hj : j ≤ c)
    {G : MvPolynomial ι K} (hG : G.IsHomogeneous j) (hnz : boxCoefficients m j G ≠ 0) :
    ∃ F : MvPolynomial ι K, F.IsHomogeneous (2 * c - j) ∧
      (frameWeight K m c * F * G).coeff (exponent m) ≠ 0 := by
  classical
  have hExists : ∃ α : BoxDegree m j, G.coeff (boxExponent α) ≠ 0 := by
    by_contra! h
    exact hnz (funext h)
  obtain ⟨β, hβ⟩ := hExists
  obtain ⟨γ, hγ⟩ := exists_boxExtension β hj (by omega)
  let δ := boxExponent γ - boxExponent β
  have hle : boxExponent β ≤ boxExponent γ := hγ
  have hindex : δ + boxExponent β = boxExponent γ := tsub_add_cancel_of_le hle
  have hdegree : δ.degree = c - j := by
    rw [Finsupp.degree_eq_sum]
    simp only [δ, Finsupp.tsub_apply, boxExponent_apply]
    rw [Finset.sum_tsub_distrib _ (fun i _ => hγ i), γ.property, β.property]
  let H := monomial δ (1 : K) * G
  have hH : H.IsHomogeneous c := by
    apply (show c - j + j = c by omega) ▸ (isHomogeneous_monomial (1 : K) hdegree).mul hG
  have hcoef : H.coeff (boxExponent γ) ≠ 0 := by
    change (monomial δ (1 : K) * G).coeff _ ≠ 0
    rw [← hindex, coeff_monomial_mul, one_mul]
    exact hβ
  have hTrunc : boxCoefficients m c H ≠ 0 := fun h => hcoef (congrFun h γ)
  have hPair : (boxPairing K).mulVec (boxCoefficients m c H) ≠ 0 := by
    intro h
    exact hTrunc (boxPairing_mulVec_injective hc hm hsize hcong
      (h.trans (Matrix.mulVec_zero (boxPairing K)).symm))
  have hα : ∃ α, (boxPairing K).mulVec (boxCoefficients m c H) α ≠ 0 := by
    by_contra! h
    exact hPair (funext h)
  obtain ⟨α, hα⟩ := hα
  rw [boxPairing_mulVec_eq_coeff α hH] at hα
  refine ⟨monomial (boxExponent α) 1 * monomial δ 1, ?_, ?_⟩
  · exact (show c + (c - j) = 2 * c - j by omega) ▸
      (isHomogeneous_monomial _ (degree_boxExponent α)).mul
        (isHomogeneous_monomial _ hdegree)
  · simpa only [H, mul_assoc] using hα

end Foulkes.FrameInterpolation
