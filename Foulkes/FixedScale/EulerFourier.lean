import Foulkes.FixedScale.FourierInversion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Topology MeasureTheory Foulkes.Finite

namespace Foulkes.FixedScale

local instance : Fact (0 < (2 : ℝ) * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem norm_fourier_at (k : ℤ) (x : Angle) : ‖fourier k x‖ = 1 :=
  Circle.norm_coe _

private theorem prod_fourier_eq_fourier_sum {ι : Type*} (s : Finset ι)
    (m : ι → ℤ) (x : Angle) :
    (∏ i ∈ s, fourier (m i) x) = fourier (∑ i ∈ s, m i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hs, fourier_add]

private noncomputable def truncatedEuler {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (N : ℕ) (x : Angle) : ℂ :=
  ∏ i, ∑ j ∈ Finset.range (N + 1), (w i * fourier 1 x)^j

noncomputable def angularEuler {ι : Type*} [Fintype ι] (w : ι → ℂ) (x : Angle) : ℂ :=
  ∏ i, (1 - w i * fourier 1 x)⁻¹

theorem completeWeight_eq_integral_truncatedEuler {ι : Type*} [Fintype ι]
    (w : ι → ℂ) {n N : ℕ} (hn : n ≤ N) :
    completeWeight w n =
      ∫ x : Angle, truncatedEuler w N x * fourier (-(n : ℤ)) x ∂AddCircle.haarAddCircle := by
  classical
  let S := Fintype.piFinset (fun _ : ι ↦ Finset.range (N + 1))
  let M (m : ι → ℕ) : ℂ := ∏ i, w i ^ m i
  let k (m : ι → ℕ) : ℤ := (∑ i, (m i : ℤ)) - n
  have he (x : Angle) :
      truncatedEuler w N x * fourier (-(n : ℤ)) x =
        ∑ m ∈ S, M m * fourier (k m) x := by
    rw [truncatedEuler, Finset.prod_univ_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    simp_rw [mul_pow, angularMonomial_pow]
    rw [Finset.prod_mul_distrib, prod_fourier_eq_fourier_sum, mul_assoc, ← fourier_add]
    rfl
  have hi (m : ι → ℕ) : Integrable (fun x : Angle ↦ M m * fourier (k m) x) AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier (k m)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hk (m : ι → ℕ) : k m = 0 ↔ (∑ i, m i) = n := by
    unfold k
    rw [sub_eq_zero, ← Nat.cast_sum]
    exact_mod_cast (Iff.rfl : (∑ i, m i) = n ↔ (∑ i, m i) = n)
  simp_rw [he]
  rw [integral_finsetSum _ (fun m _ ↦ hi m)]
  simp_rw [integral_const_mul, integral_angularMonomial, hk, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [completeWeight_eq_sum_piAntidiag]
  congr 1
  ext m
  simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Finset.mem_filter,
    S, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun hm ↦ ?_, fun hm ↦ hm.2⟩
  exact ⟨fun i ↦
    lt_of_le_of_lt ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (Finset.mem_univ i)).trans
      (hm.trans_le hn)) (Nat.lt_succ_self N), hm⟩

/-- Uniformly convergent Euler factors give the exact outer-degree Fourier
coefficient throughout the common domain of convergence. -/
theorem completeWeight_eq_integral_angularEuler {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (hw : ∀ i, ‖w i‖ < 1) (n : ℕ) :
    completeWeight w n =
      ∫ x : Angle, angularEuler w x * fourier (-(n : ℤ)) x ∂AddCircle.haarAddCircle := by
  let F (N : ℕ) (x : Angle) := truncatedEuler w N x * fourier (-(n : ℤ)) x
  let B : ℝ := ∏ i, (1 - ‖w i‖)⁻¹
  have hmeas (N : ℕ) : AEStronglyMeasurable (F N) AddCircle.haarAddCircle := by
    have hc : Continuous (fun x ↦ truncatedEuler w N x) := by
      unfold truncatedEuler
      exact continuous_finsetProd _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const.mul (fourier 1).continuous).pow j
    exact (hc.mul (fourier (-(n : ℤ))).continuous).aestronglyMeasurable
  have hbound (N : ℕ) : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖F N x‖ ≤ B := by
    apply ae_of_all
    intro x
    unfold F truncatedEuler
    rw [norm_mul, norm_fourier_at, mul_one, norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro i _
    calc
      _ ≤ ∑ j ∈ Finset.range (N + 1), ‖(w i * fourier 1 x)^j‖ :=
        norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (N + 1), ‖w i‖^j := by
        simp only [norm_pow, norm_mul, norm_fourier_at, mul_one]
      _ ≤ _ := by
        rw [← tsum_geometric_of_lt_one (norm_nonneg _) (hw i)]
        exact (summable_geometric_of_lt_one (norm_nonneg _) (hw i)).sum_le_tsum _ fun _ _ ↦ pow_nonneg (norm_nonneg _) _
  have hlim (x : Angle) : Tendsto (fun N ↦ F N x) atTop
      (𝓝 (angularEuler w x * fourier (-(n : ℤ)) x)) := by
    apply Tendsto.mul_const
    apply tendsto_finsetProd
    intro i _
    have hi : ‖w i * fourier 1 x‖ < 1 := by simpa [norm_mul, norm_fourier_at] using hw i
    exact (hasSum_geometric_of_norm_lt_one hi).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht := tendsto_integral_of_dominated_convergence _ hmeas (integrable_const B) hbound
    (ae_of_all _ hlim)
  have hconst : Tendsto (fun N ↦ ∫ x, F N x ∂AddCircle.haarAddCircle) atTop
      (𝓝 (completeWeight w n)) := by
    refine tendsto_const_nhds.congr' (((eventually_ge_atTop n)).mono fun N hN ↦ ?_)
    exact completeWeight_eq_integral_truncatedEuler w hN
  exact tendsto_nhds_unique hconst ht

theorem completeWeight_scale {ι : Type*} [Fintype ι] (w : ι → ℂ) (t : ℂ) (n : ℕ) :
    completeWeight (fun i ↦ t * w i) n = t^n * completeWeight w n := by
  classical
  simp only [completeWeight_eq_sum_piAntidiag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hm).1]


noncomputable def complexInnerWeight {r d : ℕ} (x : Fin r → ℂ) (α : InnerWeights r d) : ℂ :=
  ∏ i, x i ^ α.val i

theorem eval_plethysmWeight_eq_complex_completeWeight {r d n : ℕ} (x : Fin r → ℂ) :
    (plethysmWeight r d n).eval₂ (Int.castRingHom ℂ) x = completeWeight (complexInnerWeight (d := d) x) n := by
  unfold plethysmWeight
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) x (completeWeight (innerWeight r d) n) = _
  rw [completeWeight_map]
  congr 1
  funext α
  change (innerWeight r d α).eval₂ (Int.castRingHom ℂ) x = complexInnerWeight x α
  rw [innerWeight, MvPolynomial.eval₂_monomial, map_one, one_mul, Finsupp.prod_pow]
  simp [complexInnerWeight]

theorem norm_complexInnerWeight_angularPoint {r d : ℕ} (ρ : Fin r → ℂ) (θ : Fin r → Angle)
    (α : InnerWeights r d) :
    ‖complexInnerWeight (angularPoint ρ θ) α‖ = ∏ i, ‖ρ i‖ ^ α.val i := by
  rw [complexInnerWeight, norm_prod]
  simp only [norm_pow, angularPoint, norm_mul, norm_fourier_at, mul_one]

/-- The finite Euler product for the plethystic character, restricted to
radii for which all factors converge. Expanding the outer circle integral
selects the true outer degree before Weyl extraction. -/
theorem schurMultiplicity_mul_radii_eq_euler_integral {r : ℕ} (n d : ℕ)
    (shape : Fin r → ℕ) (ρ : Fin r → ℂ) (τ : ℂ)
    (hconv : ∀ α : InnerWeights r d, ‖τ‖ * (∏ i, ‖ρ i‖ ^ α.val i) < 1) :
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) * τ^n *
        (∏ i, ρ i ^ (shape i + weightStaircase r i)) =
      ∫ θ, (∫ φ : Angle, angularEuler (fun α : InnerWeights r d ↦
            τ * complexInnerWeight (angularPoint ρ θ) α) φ * fourier (-(n : ℤ)) φ ∂AddCircle.haarAddCircle) *
        (stripAlternant (weightStaircase r)).eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) *
        angularCharacter (fun i ↦ -((shape i + weightStaircase r i : ℕ) : ℤ)) θ ∂angularHaar (Fin r) := by
  have hInner (θ : Fin r → Angle) :
      τ^n * (plethysmWeight r d n).eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) =
        ∫ φ : Angle, angularEuler (fun α : InnerWeights r d ↦
          τ * complexInnerWeight (angularPoint ρ θ) α) φ * fourier (-(n : ℤ)) φ ∂AddCircle.haarAddCircle := by
    rw [eval_plethysmWeight_eq_complex_completeWeight, ← completeWeight_scale]
    apply completeWeight_eq_integral_angularEuler
    intro α
    simpa only [norm_mul, norm_complexInnerWeight_angularPoint] using hconv α
  rw [mul_comm (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) (τ^n),
    mul_assoc, schurMultiplicity_mul_radius_eq_integral, ← integral_const_mul]
  congr 1
  funext θ
  rw [← mul_assoc, ← mul_assoc, hInner]


noncomputable def eulerWeylIntegrand {r : ℕ} (n d : ℕ)
    (shape : Fin r → ℕ) (ρ : Fin r → ℂ) (τ : ℂ) (z : (Fin r → Angle) × Angle) : ℂ :=
  angularEuler (fun α : InnerWeights r d ↦ τ * complexInnerWeight (angularPoint ρ z.1) α) z.2 *
    fourier (-(n : ℤ)) z.2 *
    (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (angularPoint ρ z.1 i - angularPoint ρ z.1 j)) *
    angularCharacter (fun i ↦ -((shape i + weightStaircase r i : ℕ) : ℤ)) z.1

noncomputable def eulerWeylMeasure (r : ℕ) : Measure ((Fin r → Angle) × Angle) :=
  (angularHaar (Fin r)).prod AddCircle.haarAddCircle

theorem continuous_eulerWeylIntegrand {r : ℕ} (n d : ℕ) (shape : Fin r → ℕ)
    (ρ : Fin r → ℂ) (τ : ℂ)
    (hconv : ∀ α : InnerWeights r d, ‖τ‖ * (∏ i, ‖ρ i‖ ^ α.val i) < 1) :
    Continuous (eulerWeylIntegrand n d shape ρ τ) := by
  have hpoint (i : Fin r) : Continuous (fun θ : Fin r → Angle ↦ angularPoint ρ θ i) :=
    continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))
  have hProd : Continuous (fun z : (Fin r → Angle) × Angle ↦
      angularEuler (fun α : InnerWeights r d ↦ τ * complexInnerWeight (angularPoint ρ z.1) α) z.2) := by
    unfold angularEuler
    apply continuous_finsetProd
    intro α _
    have hα : Continuous (fun z : (Fin r → Angle) × Angle ↦
        τ * complexInnerWeight (angularPoint ρ z.1) α * fourier 1 z.2) :=
      (continuous_const.mul (continuous_finsetProd _ (fun i _ ↦
        ((hpoint i).comp continuous_fst).pow _))).mul ((fourier 1).continuous.comp continuous_snd)
    apply (continuous_const.sub hα).inv₀
    intro z
    have hn : ‖τ * complexInnerWeight (angularPoint ρ z.1) α * fourier 1 z.2‖ < 1 := by
      simpa only [norm_mul, norm_fourier_at, norm_complexInnerWeight_angularPoint, mul_one] using hconv α
    refine sub_ne_zero.mpr fun he ↦ ?_
    change (1 : ℂ) = τ * complexInnerWeight (angularPoint ρ z.1) α * fourier 1 z.2 at he
    rw [← he, norm_one] at hn
    exact lt_irrefl _ hn
  have hV : Continuous (fun z : (Fin r → Angle) × Angle ↦
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (angularPoint ρ z.1 i - angularPoint ρ z.1 j)) :=
    continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦ (hpoint i |>.sub (hpoint j)).comp continuous_fst
  exact ((hProd.mul ((fourier (-(n : ℤ))).continuous.comp continuous_snd)).mul hV).mul
    ((angularCharacter_continuous _).comp continuous_fst)

theorem integrable_eulerWeylIntegrand {r : ℕ} (n d : ℕ) (shape : Fin r → ℕ)
    (ρ : Fin r → ℂ) (τ : ℂ)
    (hconv : ∀ α : InnerWeights r d, ‖τ‖ * (∏ i, ‖ρ i‖ ^ α.val i) < 1) :
    Integrable (eulerWeylIntegrand n d shape ρ τ) (eulerWeylMeasure r) := by
  let _ : IsFiniteMeasure (angularHaar (Fin r)) := by unfold angularHaar; infer_instance
  unfold eulerWeylMeasure
  exact (continuous_eulerWeylIntegrand n d shape ρ τ hconv).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem schurMultiplicity_mul_radii_eq_euler_product_integral {r : ℕ} (n d : ℕ)
    (shape : Fin r → ℕ) (ρ : Fin r → ℂ) (τ : ℂ)
    (hconv : ∀ α : InnerWeights r d, ‖τ‖ * (∏ i, ‖ρ i‖ ^ α.val i) < 1) :
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) * τ^n *
        (∏ i, ρ i ^ (shape i + weightStaircase r i)) =
      ∫ z, eulerWeylIntegrand n d shape ρ τ z ∂eulerWeylMeasure r := by
  let _ : IsFiniteMeasure (angularHaar (Fin r)) := by unfold angularHaar; infer_instance
  rw [schurMultiplicity_mul_radii_eq_euler_integral n d shape ρ τ hconv]
  symm
  unfold eulerWeylMeasure
  rw [integral_prod _ (integrable_eulerWeylIntegrand n d shape ρ τ hconv)]
  congr 1
  funext θ
  unfold eulerWeylIntegrand
  dsimp only
  rw [integral_mul_const, integral_mul_const, eval₂_weylAlternant_eq_vandermonde]


/-- The two actual plethysms can be subtracted before Fourier inversion on
one common family of admissible contours. -/
theorem schurMultiplicity_sub_mul_radius_eq_euler_integral {r : ℕ} (a b : ℕ)
    (shape : Fin r → ℕ) (ρ : Fin r → ℂ) (τ : ℂ) (hτ : τ ≠ 0)
    (hsource : ∀ α : InnerWeights r b, ‖τ‖ * (∏ i, ‖ρ i‖ ^ α.val i) < 1)
    (htarget : ∀ α : InnerWeights r a, ‖τ‖ * (∏ i, ‖ρ i‖ ^ α.val i) < 1) :
    ((OAI.Problem346.FiniteCharacter.schurMultiplicity b a shape : ℂ) -
      (OAI.Problem346.FiniteCharacter.schurMultiplicity a b shape : ℂ)) *
        (∏ i, ρ i ^ (shape i + weightStaircase r i)) =
      ∫ z, (τ^b)⁻¹ * eulerWeylIntegrand b a shape ρ τ z -
        (τ^a)⁻¹ * eulerWeylIntegrand a b shape ρ τ z ∂eulerWeylMeasure r := by
  have hF := integrable_eulerWeylIntegrand a b shape ρ τ hsource
  have hQ := integrable_eulerWeylIntegrand b a shape ρ τ htarget
  rw [integral_sub (hQ.const_mul _) (hF.const_mul _), integral_const_mul, integral_const_mul,
    ← schurMultiplicity_mul_radii_eq_euler_product_integral b a shape ρ τ htarget,
    ← schurMultiplicity_mul_radii_eq_euler_product_integral a b shape ρ τ hsource]
  field_simp [hτ]

end Foulkes.FixedScale
