import Foulkes.FixedScale.BinaryOneAngle
import Mathlib.Algebra.MvPolynomial.Funext

open Foulkes.Finite MvPolynomial MeasureTheory
open scoped Real

namespace Foulkes.FixedScale

noncomputable def binaryTailAlphabet (r v : ℕ) (a : InnerWeights r v) : TailPolynomial r :=
  ∏ i, X i ^ a.val i

noncomputable def binaryTailCauchyCoefficient {r s v : ℕ}
    (l : Fin s → ℕ) : TailPolynomial r :=
  (Matrix.of fun j i : Fin s ↦ if weightStaircase s j ≤ l i then
    completeWeight (binaryTailAlphabet r v) (l i - weightStaircase s j) else 0).det

theorem eval_binaryTailAlphabet {r v : ℕ} (y : Fin r → ℂ) (a : InnerWeights r v) :
    (binaryTailAlphabet r v a).eval y = complexInnerWeight y a := by
  simp [binaryTailAlphabet, complexInnerWeight]

theorem eval_binaryTailCauchyCoefficient {r s v : ℕ} (y : Fin r → ℂ) (l : Fin s → ℕ) :
    (binaryTailCauchyCoefficient (r := r) (v := v) l).eval y =
      rectangularCauchyCoefficient (complexInnerWeight (d := v) y) l := by
  unfold binaryTailCauchyCoefficient rectangularCauchyCoefficient
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (MvPolynomial.eval y) (if weightStaircase s i ≤ l j then
      completeWeight (binaryTailAlphabet r v) (l j-weightStaircase s i) else 0) =
    if weightStaircase s i ≤ l j then completeWeight (complexInnerWeight y)
      (l j-weightStaircase s i) else 0
  split_ifs
  · rw [completeWeight_map]
    congr 1
    exact funext (eval_binaryTailAlphabet y)
  · exact map_zero _

/-- The actual color expansion is an identity of polynomials in the
tail letters, so its tail coefficients can be extracted termwise. -/
theorem binaryTailColorComplete_eq_cauchyBranch {r d : ℕ}
    (x : Fin 2 → ℂ) (hx : x 0 ≠ 0) (v : Fin (d+1)) (n : ℕ) :
    completeWeight (binaryTailColorWeight (r := r) x v) n =
      ∑ l ∈ StrictExponents (d-v.val+1) (n + ∑ i, weightStaircase (d-v.val+1) i),
        C (schurBranchValue (d-v.val+1) (l ∘ Fin.rev)
          (fun i ↦ (x 0)^(d-v.val)*(x 1/x 0)^i.val)) *
          binaryTailCauchyCoefficient (r := r) (v := v.val) l := by
  apply MvPolynomial.funext
  intro y
  simp only [completeWeight_map, map_sum, map_mul, eval_C, eval_binaryTailCauchyCoefficient]
  have he : (fun a ↦ (MvPolynomial.eval y) (binaryTailColorWeight (r := r) x v a)) =
      binaryColorWeight x y v := by
    funext a
    simp [binaryTailColorWeight, binaryColorWeight, complexInnerWeight]
  rw [he, binaryColor_completeWeight_eq_cauchyBranch x y v hx]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact mul_comm _ _

private def zeroTailExponent (r : ℕ) : InnerWeights r 0 :=
  ⟨fun _ ↦ 0, Finset.mem_piAntidiag.mpr ⟨by simp,fun _ _ ↦ Finset.mem_univ _⟩⟩

private theorem innerWeights_zero_apply {r : ℕ} (a : InnerWeights r 0) (i : Fin r) :
    a.val i = 0 := by
  have h := (Finset.mem_piAntidiag.mp a.property).1
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a.val j))
    (Finset.mem_univ i)).trans_eq h)

private def zeroColorEquiv (r d : ℕ) :
    BinaryColorAlphabet r d 0 ≃ InnerWeights 2 d where
  toFun a := a.1
  invFun a := (a, zeroTailExponent r)
  left_inv a := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      exact (innerWeights_zero_apply a.2 i).symm
  right_inv _ := rfl

theorem binaryTailColorComplete_zero {r d : ℕ} (x : Fin 2 → ℂ) (n : ℕ) :
    completeWeight (binaryTailColorWeight (r := r) (d := d) x 0) n =
      C (completeWeight (complexInnerWeight (d := d) x) n) := by
  rw [completeWeight_map, ← completeWeight_equiv (zeroColorEquiv r d).symm]
  congr 1
  funext a
  change C (complexInnerWeight x a) * (∏ i : Fin r, (X i : TailPolynomial r)^0) = _
  simp

def binaryPositiveColorExponents (d : ℕ) :=
  (v : Fin d) → Fin (d-v.succ.val+1) → ℕ

def binaryCauchyShapes {d : ℕ} (m : Fin (d+1) → ℕ) :
    Finset (binaryPositiveColorExponents d) :=
  Fintype.piFinset (fun v : Fin d ↦
    StrictExponents (d-v.succ.val+1) (m v.succ + ∑ i, weightStaircase (d-v.succ.val+1) i))

noncomputable def binaryGroupedHeadFactor {d : ℕ} (x : Fin 2 → ℂ)
    (m : Fin (d+1) → ℕ) (l : binaryPositiveColorExponents d) : ℂ :=
  completeWeight (complexInnerWeight (d := d) x) (m 0) *
    ∏ v : Fin d, schurBranchValue (d-v.succ.val+1) (l v ∘ Fin.rev)
      (fun i ↦ (x 0)^(d-v.succ.val)*(x 1/x 0)^i.val)

noncomputable def binaryGroupedTailFactor {r d : ℕ} (i j : ℕ)
    (l : binaryPositiveColorExponents d) : TailPolynomial r :=
  binaryTailAlternant r * MvPolynomial.esymm (Fin r) ℂ i * MvPolynomial.esymm (Fin r) ℂ j *
    ∏ v : Fin d, binaryTailCauchyCoefficient (v := v.succ.val) (l v)

theorem binaryTailTerm_eq_grouped_cauchy {r d : ℕ} (x : Fin 2 → ℂ) (hx : x 0 ≠ 0)
    (m : Fin (d+1) → ℕ) (i j : ℕ) :
    binaryTailTerm (r := r) x m i j = ∑ l ∈ binaryCauchyShapes m,
      C (binaryGroupedHeadFactor x m l) * binaryGroupedTailFactor i j l := by
  unfold binaryTailTerm binaryTailColorProduct
  rw [Fin.prod_univ_succ, binaryTailColorComplete_zero]
  simp_rw [binaryTailColorComplete_eq_cauchyBranch x hx]
  rw [Finset.prod_univ_sum]
  change _ * (_ * ∑ l ∈ binaryCauchyShapes m, _) = _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]
  unfold binaryGroupedHeadFactor binaryGroupedTailFactor
  rw [map_mul, map_prod]
  ring

noncomputable def binaryGroupedTailCoefficient {r d : ℕ} (tail : Fin r → ℕ) (i j : ℕ)
    (l : binaryPositiveColorExponents d) : ℂ :=
  (binaryGroupedTailFactor i j l).coeff (stripExponent (fun h ↦ tail h + weightStaircase r h))

theorem binaryWeylTailCoefficient_eq_grouped_sum {r n d : ℕ} (tail : Fin r → ℕ) (β θ : ℝ) :
    binaryWeylTailCoefficient n d tail β θ =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (d+1))) n,
        ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
          if (∑ v, v.val * m v) + i + j = ∑ h, tail h then
            ∑ l ∈ binaryCauchyShapes m,
              binaryHeadFactor r i j (binaryHeadOnContour β θ) *
              binaryGroupedHeadFactor (binaryHeadOnContour β θ) m l *
              binaryGroupedTailCoefficient tail i j l
          else 0 := by
  have hx : binaryHeadOnContour β θ 0 ≠ 0 := by
    rw [binaryHeadOnContour_eq_exp, Fin.cons_zero]
    exact Complex.exp_ne_zero _
  unfold binaryWeylTailCoefficient
  rw [binaryTailCoefficient_eq_filtered_sum]
  simp_rw [binaryTailTerm_eq_grouped_cauchy _ hx, coeff_sum, coeff_C_mul, Finset.mul_sum, ← mul_assoc]
  rfl

theorem continuous_schurBranchValue_on {X : Type*} [TopologicalSpace X] {s : ℕ}
    (l : Fin s → ℕ) (x : X → Fin s → ℂ) (hx : ∀ i, Continuous (fun t ↦ x t i)) :
    Continuous (fun t ↦ schurBranchValue s l (x t)) := by
  induction s with
  | zero => exact continuous_const
  | succ s ih =>
    simp only [schurBranchValue]
    apply continuous_finsetSum
    intro k _
    exact ((hx 0).pow _).mul (ih (alternantInterlace l k) (fun t ↦ Fin.tail (x t))
      (fun i ↦ hx i.succ))

theorem continuous_binaryHeadOnContour_angles (β : ℝ) (i : Fin 2) :
    Continuous (fun θ ↦ binaryHeadOnContour β θ i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [binaryHeadOnContour, Fin.cons_zero]
    fun_prop
  · simp only [binaryHeadOnContour, Fin.cons_succ]
    fun_prop

theorem binaryHeadOnContour_ne_zero (β θ : ℝ) (i : Fin 2) :
    binaryHeadOnContour β θ i ≠ 0 := by
  rw [binaryHeadOnContour_eq_exp]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact Complex.exp_ne_zero _
  · exact Complex.exp_ne_zero _

theorem continuous_binaryGroupedHeadFactor {d : ℕ} (m : Fin (d+1) → ℕ)
    (l : binaryPositiveColorExponents d) (β : ℝ) :
    Continuous (fun θ ↦ binaryGroupedHeadFactor (binaryHeadOnContour β θ) m l) := by
  unfold binaryGroupedHeadFactor
  have hx (i : Fin 2) := continuous_binaryHeadOnContour_angles β i
  have hComplete : Continuous (fun θ ↦
      completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β θ)) (m 0)) := by
    simp_rw [completeWeight_eq_sum_piAntidiag]
    apply continuous_finsetSum
    intro n _
    apply continuous_finsetProd
    intro a _
    exact (continuous_finsetProd _ fun i _ ↦ (hx i).pow _).pow _
  refine hComplete.mul (continuous_finsetProd _ (fun v _ ↦ ?_))
  exact continuous_schurBranchValue_on _ _ (fun i ↦ ((hx 0).pow _).mul
    (((hx 1).div (hx 0) (fun θ ↦ binaryHeadOnContour_ne_zero β θ 0)).pow _))

noncomputable def binaryContourIntegral (f : ℝ → ℂ) : ℂ :=
  ((2*Real.pi : ℝ)⁻¹ : ℝ) • ∫ θ in -Real.pi..Real.pi, f θ

theorem binaryContourIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    binaryContourIntegral (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, binaryContourIntegral (f i) := by
  unfold binaryContourIntegral
  rw [intervalIntegral.integral_finsetSum (fun i hi ↦ (hf i hi).intervalIntegrable _ _),
    Finset.smul_sum]

theorem binaryContourIntegral_mul_const (f : ℝ → ℂ) (c : ℂ) :
    binaryContourIntegral (fun θ ↦ c*f θ) = c*binaryContourIntegral f := by
  unfold binaryContourIntegral
  rw [intervalIntegral.integral_const_mul]
  simp only [Algebra.smul_def]
  ring

noncomputable def binaryGroupedContourIntegrand {d : ℕ} (m : Fin (d+1) → ℕ)
    (l : binaryPositiveColorExponents d) (u β θ : ℝ) : ℂ :=
  2*Complex.sinh (binaryVerticalPoint β θ/2) *
    binaryGroupedHeadFactor (binaryHeadOnContour β θ) m l *
    Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ)

noncomputable def binaryGroupedContourIntegral {d : ℕ} (m : Fin (d+1) → ℕ)
    (l : binaryPositiveColorExponents d) (u β : ℝ) : ℂ :=
  binaryContourIntegral (binaryGroupedContourIntegrand m l u β)

noncomputable def binaryShiftedFrequency (u : ℝ) (i j : ℕ) : ℝ :=
  u + ((i : ℝ)-j)/2

theorem continuous_binaryGroupedContourIntegrand {d : ℕ} (m : Fin (d+1) → ℕ)
    (l : binaryPositiveColorExponents d) (u β : ℝ) :
    Continuous (binaryGroupedContourIntegrand m l u β) := by
  unfold binaryGroupedContourIntegrand
  have hhead := continuous_binaryGroupedHeadFactor m l β
  have hvertical : Continuous (binaryVerticalPoint β) := by unfold binaryVerticalPoint; fun_prop
  have hsinh : Continuous (fun θ ↦ 2*Complex.sinh (binaryVerticalPoint β θ/2)) := by
    exact continuous_const.mul (Complex.continuous_sinh.comp (hvertical.div_const _))
  exact (hsinh.mul hhead).mul (by fun_prop)

theorem binaryHeadFactor_absorb_phase {r i j : ℕ} (hi : i ≤ r) (hj : j ≤ r)
    (P : ℂ) (u β θ : ℝ) :
    binaryHeadFactor r i j (binaryHeadOnContour β θ) * P *
      Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ) =
      (-1 : ℂ)^(i+j) * (2*Complex.sinh (binaryVerticalPoint β θ/2)*P*
        Complex.exp (-(binaryShiftedFrequency u i j : ℂ)*binaryVerticalPoint β θ)) := by
  let z := binaryVerticalPoint β θ
  rw [binaryHeadFactor,binaryHeadOnContour_eq_exp]
  change (-1 : ℂ)^(i+j)*Complex.exp (z/2)^(r-i)*Complex.exp (-z/2)^(r-j)*
      (Complex.exp (z/2)-Complex.exp (-z/2))*P*Complex.exp (-(u : ℂ)*z) = _
  have hroot : Complex.exp (z/2)-Complex.exp (-z/2) = 2*Complex.sinh (z/2) := by
    unfold Complex.sinh
    ring
  have hphase : Complex.exp (z/2)^(r-i)*Complex.exp (-z/2)^(r-j)*Complex.exp (-(u : ℂ)*z) =
      Complex.exp (-(binaryShiftedFrequency u i j : ℂ)*z) := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add, binaryShiftedFrequency]
    congr 1
    rw [Nat.cast_sub hi, Nat.cast_sub hj]
    push_cast
    ring
  rw [hroot, ← hphase]
  ring

/-- The exact one-angle integral of the actual Schur coefficient, as a
finite sum of signed Cauchy terms with the Weyl phase shift. -/
theorem schurMultiplicity_eq_binary_grouped_inversion {r : ℕ}
    (n d : ℕ) (shape : Fin (r+2) → ℕ) (hsize : ∑ h, shape h = d*n) (β : ℝ) :
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (d+1))) n,
        ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
          if (∑ v, v.val*m v)+i+j=∑ h : Fin r, shape h.succ.succ then
            ∑ l ∈ binaryCauchyShapes m, (-1 : ℂ)^(i+j) *
              binaryGroupedTailCoefficient (fun h ↦ shape h.succ.succ) i j l *
              binaryGroupedContourIntegral m l (binaryShiftedFrequency (binarySchurFrequency shape) i j) β
          else 0 := by
  classical
  let u := binarySchurFrequency shape
  let tail : Fin r → ℕ := fun i ↦ shape i.succ.succ
  let ms := Finset.piAntidiag (Finset.univ : Finset (Fin (d+1))) n
  let ks := Finset.range (r+1)
  let W (m : Fin (d+1) → ℕ) (i j : ℕ) (l : binaryPositiveColorExponents d) (θ : ℝ) :=
    (-1 : ℂ)^(i+j)*binaryGroupedTailCoefficient tail i j l*
      binaryGroupedContourIntegrand m l (binaryShiftedFrequency u i j) β θ
  let V (m : Fin (d+1) → ℕ) (i j : ℕ) (θ : ℝ) :=
    if (∑ v, v.val*m v)+i+j=∑ h : Fin r, tail h then ∑ l ∈ binaryCauchyShapes m, W m i j l θ else 0
  have hW (m : Fin (d+1) → ℕ) (i j : ℕ) (l : binaryPositiveColorExponents d) :
      Continuous (W m i j l) := continuous_const.mul (continuous_binaryGroupedContourIntegrand _ _ _ _)
  have hV (m : Fin (d+1) → ℕ) (i j : ℕ) : Continuous (V m i j) := by
    dsimp only [V]
    split_ifs
    · exact continuous_finsetSum _ (fun l _ ↦ hW _ _ _ l)
    · exact continuous_const
  have hpoint (θ : ℝ) :
      binaryWeylTailCoefficient n d tail β θ * Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ) =
        ∑ m ∈ ms, ∑ i ∈ ks, ∑ j ∈ ks, V m i j θ := by
    rw [binaryWeylTailCoefficient_eq_grouped_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ ↦ Finset.sum_congr rfl (fun i hi ↦
      Finset.sum_congr rfl (fun j hj ↦ ?_)))
    dsimp only [V]
    split_ifs
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hex := binaryHeadFactor_absorb_phase (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (binaryGroupedHeadFactor (binaryHeadOnContour β θ) m l)
        u β θ
      dsimp only [W, binaryGroupedContourIntegrand]
      linear_combination (binaryGroupedTailCoefficient tail i j l)*hex
    · exact zero_mul _
  have hI (m : Fin (d+1) → ℕ) (i j : ℕ) :
      binaryContourIntegral (V m i j) =
        if (∑ v, v.val*m v)+i+j=∑ h : Fin r, tail h then
          ∑ l ∈ binaryCauchyShapes m, (-1 : ℂ)^(i+j) * binaryGroupedTailCoefficient tail i j l *
            binaryGroupedContourIntegral m l (binaryShiftedFrequency u i j) β
        else 0 := by
    dsimp only [V]
    split_ifs
    · rw [binaryContourIntegral_sum _ _ (fun l _ ↦ hW _ _ _ l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact binaryContourIntegral_mul_const _ _
    · simp [binaryContourIntegral]
  rw [schurMultiplicity_eq_binary_one_angle n d shape hsize β]
  change binaryContourIntegral (fun θ ↦
    binaryWeylTailCoefficient n d tail β θ * Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ)) = _
  simp_rw [hpoint]
  rw [binaryContourIntegral_sum _ _ (fun m _ ↦ continuous_finsetSum ks (fun i _ ↦
    continuous_finsetSum ks (fun j _ ↦ hV m i j)))]
  simp_rw [binaryContourIntegral_sum ks _ (fun i _ ↦ continuous_finsetSum ks (fun j _ ↦ hV _ i j)),
    binaryContourIntegral_sum ks _ (fun j _ ↦ hV _ _ j), hI]
  rfl

end Foulkes.FixedScale
