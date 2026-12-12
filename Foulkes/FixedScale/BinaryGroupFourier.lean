import Foulkes.FixedScale.BinaryTailCoefficient

open Foulkes.Finite MeasureTheory Filter Topology
open MvPolynomial

namespace Foulkes.FixedScale

local instance : Fact (0 < (2 : ℝ) * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

theorem eval_binaryTailSpecialize {r : ℕ} (x : Fin 2 → ℂ) (y : Fin r → ℂ)
    (p : MvPolynomial (Fin (r+2)) ℤ) :
    (binaryTailSpecialize x p).eval y =
      p.eval₂ (Int.castRingHom ℂ) (binaryCoordinateJoin x y) := by
  have he : (MvPolynomial.eval y).comp (binaryTailSpecialize x) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (binaryCoordinateJoin x y) := by
    ext i : 1
    · exact Subsingleton.elim _ _
    · simp only [RingHom.comp_apply, binaryTailSpecialize, eval₂Hom_X']
      cases i using Fin.cases with
      | zero => simp [binaryTailPoint, binaryCoordinateJoin]
      | succ i =>
        cases i using Fin.cases with
        | zero => simp [binaryTailPoint, binaryCoordinateJoin]
        | succ j => simp [binaryTailPoint, binaryCoordinateJoin]
  exact DFunLike.congr_fun he p

private theorem continuous_angular_cons {r : ℕ} (t : Angle) :
    Continuous (fun x : Fin r → Angle ↦ (Fin.cons t x : Fin (r+1) → Angle)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact continuous_apply i

/-- Split one Haar angle off a finite angular torus. -/
theorem angularHaar_integral_cons {r : ℕ} {f : (Fin (r+1) → Angle) → ℂ}
    (hf : Continuous f) :
    (∫ z, f z ∂angularHaar (Fin (r+1))) =
      ∫ t : Angle, (∫ z, f (Fin.cons t z) ∂angularHaar (Fin r)) ∂AddCircle.haarAddCircle := by
  let μ := fun _ : Fin (r+1) ↦ (AddCircle.haarAddCircle : Measure Angle)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) ↦ Angle) 0).symm
  have hm : MeasurePreserving e (AddCircle.haarAddCircle.prod (angularHaar (Fin r)))
      (angularHaar (Fin (r+1))) := (measurePreserving_piFinSuccAbove μ 0).symm
  let _ : IsFiniteMeasure (angularHaar (Fin (r+1))) := by unfold angularHaar; infer_instance
  let _ : IsFiniteMeasure (angularHaar (Fin r)) := by unfold angularHaar; infer_instance
  have hfi : Integrable f (angularHaar (Fin (r+1))) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have him : Integrable (f ∘ e) (AddCircle.haarAddCircle.prod (angularHaar (Fin r))) :=
    (hm.integrable_comp_emb e.measurableEmbedding).2 hfi
  rw [← hm.integral_comp' f]
  change (∫ x, (f ∘ e) x ∂AddCircle.haarAddCircle.prod (angularHaar (Fin r))) = _
  rw [integral_prod _ him]
  congr 1
  funext t
  congr 1
  funext z
  change f (Fin.insertNth 0 t z) = f (Fin.cons t z)
  rw [Fin.insertNth_zero]
  simp

theorem angularHaar_integral_binary_tail {r : ℕ} {f : (Fin (r+2) → Angle) → ℂ}
    (hf : Continuous f) :
    (∫ z, f z ∂angularHaar (Fin (r+2))) =
      ∫ t₀ : Angle, (∫ t₁ : Angle, (∫ z, f (Fin.cons t₀ (Fin.cons t₁ z))
        ∂angularHaar (Fin r)) ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle := by
  rw [angularHaar_integral_cons hf]
  congr 1
  funext t
  exact angularHaar_integral_cons (hf.comp (continuous_angular_cons t))

private theorem continuous_eval₂_angularPoint {ι : Type*} [Fintype ι]
    (ρ : ι → ℂ) (p : MvPolynomial ι ℤ) :
    Continuous (fun z ↦ p.eval₂ (Int.castRingHom ℂ) (angularPoint ρ z)) := by
  simp_rw [MvPolynomial.eval₂_eq']
  apply continuous_finsetSum
  intro m _
  exact continuous_const.mul (continuous_finsetProd _ (fun i _ ↦
    (continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))).pow _))

private theorem angularCharacter_binary_tail {r : ℕ}
    (k : Fin (r+2) → ℤ) (t₀ t₁ : Angle) (z : Fin r → Angle) :
    angularCharacter k (Fin.cons t₀ (Fin.cons t₁ z)) =
      fourier (k 0) t₀ * fourier (k (Fin.succ (0 : Fin (r+1)))) t₁ *
        angularCharacter (fun i ↦ k i.succ.succ) z := by
  simp [angularCharacter, Fin.prod_univ_succ, mul_assoc]

private theorem weightStaircase_binary_tail {r : ℕ} (i : Fin r) :
    weightStaircase (r+2) i.succ.succ = weightStaircase r i := by
  unfold weightStaircase
  simp only [Fin.val_succ]
  omega

/-- The true Schur coefficient is a two-angle Fourier coefficient of the
polynomial obtained by exact tail Weyl extraction. -/
theorem schurMultiplicity_eq_binary_tail_Fourier {r : ℕ}
    (n d : ℕ) (shape : Fin (r+2) → ℕ) (ρ : Fin 2 → ℂ) :
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) *
      ρ 0^(shape 0 + weightStaircase (r+2) 0) *
      ρ 1^(shape (Fin.succ (0 : Fin (r+1))) + weightStaircase (r+2) (Fin.succ 0)) =
      ∫ t₀ : Angle, (∫ t₁ : Angle,
        (binaryTailSpecialize
          (angularPoint ρ (Fin.cons t₀ (fun _ : Fin 1 ↦ t₁)))
          (plethysmWeight (r+2) d n * stripAlternant (weightStaircase (r+2)))).coeff
          (stripExponent (fun i : Fin r ↦ shape i.succ.succ + weightStaircase r i)) *
        fourier (-((shape 0 + weightStaircase (r+2) 0 : ℕ) : ℤ)) t₀ *
        fourier (-((shape (Fin.succ (0 : Fin (r+1))) + weightStaircase (r+2) (Fin.succ 0) : ℕ) : ℤ)) t₁
        ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle := by
  let p := plethysmWeight (r+2) d n * stripAlternant (weightStaircase (r+2))
  let R := binaryCoordinateJoin ρ (fun _ : Fin r ↦ 1)
  let k (i : Fin (r+2)) : ℤ := -((shape i + weightStaircase (r+2) i : ℕ) : ℤ)
  let f (z : Fin (r+2) → Angle) := p.eval₂ (Int.castRingHom ℂ) (angularPoint R z) * angularCharacter k z
  let tailExp := stripExponent (fun i : Fin r ↦ shape i.succ.succ + weightStaircase r i)
  have hF : Continuous f :=
    (continuous_eval₂_angularPoint R p).mul (angularCharacter_continuous k)
  have hFull : (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) *
      ρ 0^(shape 0 + weightStaircase (r+2) 0) *
      ρ 1^(shape (Fin.succ (0 : Fin (r+1))) + weightStaircase (r+2) (Fin.succ 0)) =
      ∫ z, f z ∂angularHaar (Fin (r+2)) := by
    have he := schurMultiplicity_mul_radius_eq_integral n d shape R
    simpa [f,p,R,k,binaryCoordinateJoin, Fin.prod_univ_succ, mul_assoc] using he
  rw [hFull, angularHaar_integral_binary_tail hF]
  congr 1
  funext t₀
  congr 1
  funext t₁
  let x := angularPoint ρ (Fin.cons t₀ (fun _ : Fin 1 ↦ t₁))
  have hpoint (z : Fin r → Angle) :
      angularPoint R (Fin.cons t₀ (Fin.cons t₁ z)) =
        binaryCoordinateJoin x (angularPoint (fun _ : Fin r ↦ 1) z) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl
  have hk (i : Fin r) : k i.succ.succ = -(tailExp i : ℤ) := by
    simp [k, tailExp, weightStaircase_binary_tail]
  have hInner :
      (∫ z, (binaryTailSpecialize x p).eval (angularPoint (fun _ : Fin r ↦ 1) z) *
          angularCharacter (fun i ↦ -(tailExp i : ℤ)) z ∂angularHaar (Fin r)) =
        (binaryTailSpecialize x p).coeff tailExp := by
    simpa using integral_eval₂_angularPoint_mul_character (RingHom.id ℂ)
      (binaryTailSpecialize x p) (fun _ : Fin r ↦ 1) tailExp
  have he (z : Fin r → Angle) :
      f (Fin.cons t₀ (Fin.cons t₁ z)) =
        ((binaryTailSpecialize x p).eval (angularPoint (fun _ : Fin r ↦ 1) z) *
          angularCharacter (fun i ↦ -(tailExp i : ℤ)) z) *
        fourier (k 0) t₀ * fourier (k (Fin.succ (0 : Fin (r+1)))) t₁ := by
    unfold f
    rw [hpoint, angularCharacter_binary_tail, ← eval_binaryTailSpecialize, show
      (fun i ↦ k i.succ.succ) = fun i ↦ -(tailExp i : ℤ) from funext hk]
    ring
  simp_rw [he]
  rw [integral_mul_const, integral_mul_const, hInner]

end Foulkes.FixedScale
