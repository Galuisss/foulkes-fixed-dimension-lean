import Foulkes.FixedScale.EulerFourier
import Foulkes.Finite.YoungCauchyPower
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open Foulkes.Finite

namespace Foulkes.FixedScale

private def binaryHeadExponents {r : ℕ} (a : Fin (r + 2) → ℕ) : Fin 2 → ℕ :=
  Fin.cons (a 0) (fun _ ↦ a (Fin.succ (0 : Fin (r + 1))))

def binaryTailDegree {r d : ℕ} (α : InnerWeights (r + 2) d) : Fin (d + 1) :=
  ⟨∑ i : Fin r, α.val i.succ.succ, by
    have hs := (Finset.mem_piAntidiag.mp α.property).1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
    omega⟩

private theorem binary_head_sum {r d : ℕ} (α : InnerWeights (r + 2) d) :
    (∑ i : Fin 2, binaryHeadExponents α.val i) = d - (binaryTailDegree α).val := by
  have hs := (Finset.mem_piAntidiag.mp α.property).1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
  rw [Fin.sum_univ_two]
  change α.val 0 + α.val (Fin.succ (0 : Fin (r+1))) =
    d - (∑ i : Fin r, α.val i.succ.succ)
  omega

private def binaryColorFiberEquiv (r d : ℕ) (v : Fin (d + 1)) :
    {α : InnerWeights (r + 2) d // binaryTailDegree α = v} ≃
      InnerWeights 2 (d - v.val) × InnerWeights r v.val where
  toFun α :=
    ⟨⟨binaryHeadExponents α.val.val, by
      simpa only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true] using
        (binary_head_sum α.val).trans (by rw [α.property])⟩,
    ⟨fun i ↦ α.val.val i.succ.succ, by
      have h := congrArg Fin.val α.property
      simpa only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, binaryTailDegree] using h⟩⟩
  invFun p := ⟨⟨Fin.cons (p.1.val 0) (Fin.cons (p.1.val 1) p.2.val), by
    have h₁ := (Finset.mem_piAntidiag.mp p.1.property).1
    have h₂ := (Finset.mem_piAntidiag.mp p.2.property).1
    rw [Fin.sum_univ_two] at h₁
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change p.1.val 0 + (p.1.val 1 + ∑ i : Fin r, p.2.val i) = d
    rw [h₂]
    have := v.isLt
    omega⟩, by
    apply Fin.ext
    simpa only [binaryTailDegree, Fin.cons_succ] using (Finset.mem_piAntidiag.mp p.2.property).1⟩
  left_inv α := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => rfl
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      fin_cases i <;> rfl
    · apply Subtype.ext
      rfl

abbrev BinaryColorAlphabet (r d : ℕ) (v : Fin (d + 1)) :=
  InnerWeights 2 (d - v.val) × InnerWeights r v.val

/-- Each actual inner monomial has a unique binary part, tail part, and
tail degree. -/
def binaryColorEquiv (r d : ℕ) :
    InnerWeights (r + 2) d ≃ Σ v : Fin (d + 1), BinaryColorAlphabet r d v :=
  (Equiv.sigmaFiberEquiv binaryTailDegree).symm.trans (Equiv.sigmaCongrRight (binaryColorFiberEquiv r d))

/-- Coefficients of a product of complete series enumerate color counts. -/
theorem completeWeight_sigma {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (w : (Σ i, κ i) → R) (n : ℕ) :
    completeWeight w n =
      ∑ m ∈ Finset.piAntidiag Finset.univ n, ∏ i, completeWeight (fun a : κ i ↦ w ⟨i,a⟩) (m i) := by
  classical
  unfold completeWeight completeSeries
  rw [Fintype.prod_sigma, PowerSeries.coeff_prod]
  simp only [Finset.finsuppAntidiag, Finset.sum_map]
  change (∑ m ∈ (Finset.piAntidiag (Finset.univ : Finset ι) n).attach,
    ∏ i, PowerSeries.coeff (m.val i) (∏ a : κ i, weightGeom (w ⟨i,a⟩))) = _
  exact Finset.sum_attach _ (fun m : ι → ℕ ↦ ∏ i, PowerSeries.coeff (m i) (∏ a : κ i, weightGeom (w ⟨i,a⟩)))

def binaryCoordinateJoin {r : ℕ} {R : Type*} (x : Fin 2 → R) (y : Fin r → R) : Fin (r+2) → R :=
  Fin.cons (x 0) (Fin.cons (x 1) y)

noncomputable def binaryColorWeight {r d : ℕ} (x : Fin 2 → ℂ) (y : Fin r → ℂ)
    (v : Fin (d+1)) (α : BinaryColorAlphabet r d v) : ℂ :=
  complexInnerWeight x α.1 * complexInnerWeight y α.2

private theorem complexInnerWeight_binaryColor {r d : ℕ} (x : Fin 2 → ℂ) (y : Fin r → ℂ)
    (p : Σ v : Fin (d+1), BinaryColorAlphabet r d v) :
    complexInnerWeight (binaryCoordinateJoin x y) ((binaryColorEquiv r d).symm p) =
      binaryColorWeight x y p.1 p.2 := by
  rcases p with ⟨v, a, b⟩
  change (∏ i : Fin (r+2), binaryCoordinateJoin x y i ^
    (Fin.cons (a.val 0) (Fin.cons (a.val 1) b.val) i)) =
      (∏ i : Fin 2, x i ^ a.val i) * ∏ i : Fin r, y i ^ b.val i
  rw [Fin.prod_univ_two]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, binaryCoordinateJoin, mul_assoc]

/-- The actual plethystic character on two binary variables and a tail
is the product convolution over the tail-degree colors. -/
theorem eval_plethysmWeight_eq_binaryColor_sum {r d n : ℕ} (x : Fin 2 → ℂ) (y : Fin r → ℂ) :
    (plethysmWeight (r+2) d n).eval₂ (Int.castRingHom ℂ) (binaryCoordinateJoin x y) =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (d+1))) n,
        ∏ v, completeWeight (binaryColorWeight x y v) (m v) := by
  rw [eval_plethysmWeight_eq_complex_completeWeight]
  rw [← completeWeight_equiv (binaryColorEquiv r d).symm]
  simp_rw [complexInnerWeight_binaryColor]
  exact completeWeight_sigma (κ := BinaryColorAlphabet r d) (fun p ↦ binaryColorWeight x y p.1 p.2) n


noncomputable def binaryElementary {r : ℕ} {R : Type*} [CommSemiring R] (y : Fin r → R) (k : ℕ) : R :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)), ∏ i ∈ s, y i

theorem binaryElementary_eq_eval_esymm {r : ℕ} {R : Type*} [CommSemiring R] (y : Fin r → R) (k : ℕ) :
    binaryElementary y k = MvPolynomial.eval y (MvPolynomial.esymm (Fin r) R k) := by
  simp [binaryElementary, MvPolynomial.esymm, map_sum, map_prod]

/-- Expansion of one set of binary-tail roots, with exactly the elementary
symmetric factors and signs appearing in the binary extraction. -/
theorem binary_crossRoots_eq_elementary {r : ℕ} {R : Type*} [CommRing R] (x : R) (y : Fin r → R) :
    (∏ i : Fin r, (x - y i)) =
      ∑ k ∈ Finset.range (r+1), (-1 : R)^k * x^(r-k) * binaryElementary y k := by
  classical
  have he : (∏ i : Fin r, (x - y i)) =
      ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
        (∏ i ∈ s, -y i) * ∏ _i ∈ (Finset.univ \ s), x := by
    simpa only [sub_eq_add_neg, add_comm] using
      Finset.prod_add (fun i : Fin r ↦ -y i) (fun _ ↦ x) Finset.univ
  rw [he, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k hk
  unfold binaryElementary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hcard := (Finset.mem_powersetCard.mp hs).2
  have hsub := (Finset.mem_powersetCard.mp hs).1
  rw [Finset.prod_neg, Finset.prod_const, Finset.card_sdiff_of_subset hsub, hcard,
    Finset.card_univ, Fintype.card_fin]
  ring

theorem eval₂_weylAlternant_binary_join {r : ℕ} {R : Type*} [CommRing R] (x : Fin 2 → R) (y : Fin r → R) :
    (stripAlternant (weightStaircase (r+2))).eval₂ (Int.castRingHom R) (binaryCoordinateJoin x y) =
      (x 0 - x 1) * (stripAlternant (weightStaircase r)).eval₂ (Int.castRingHom R) y *
        (∏ i : Fin r, (x 0 - y i)) * ∏ i : Fin r, (x 1 - y i) := by
  simp only [eval₂_weylAlternant_eq_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero,
    Fin.prod_Ioi_succ, binaryCoordinateJoin, Fin.cons_zero, Fin.cons_succ]
  ring

theorem eval₂_weylAlternant_binary_elementary {r : ℕ} {R : Type*} [CommRing R] (x : Fin 2 → R) (y : Fin r → R) :
    (stripAlternant (weightStaircase (r+2))).eval₂ (Int.castRingHom R) (binaryCoordinateJoin x y) =
      ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
        (-1 : R)^(i+j) * x 0^(r-i) * x 1^(r-j) * (x 0 - x 1) *
          binaryElementary y i * binaryElementary y j *
          (stripAlternant (weightStaircase r)).eval₂ (Int.castRingHom R) y := by
  rw [eval₂_weylAlternant_binary_join, binary_crossRoots_eq_elementary, binary_crossRoots_eq_elementary]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

end Foulkes.FixedScale
