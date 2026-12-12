import Foulkes.FixedScale.BinaryComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Floor.Semifield

namespace Foulkes.FixedScale

noncomputable def bernoulliPhase (p θ : ℝ) : ℂ :=
  ((1-p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

theorem bernoulliPhase_norm_sq (p θ : ℝ) :
    ‖bernoulliPhase p θ‖^2 = 1 - 2 * p * (1-p) * (1 - Real.cos θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, bernoulliPhase]
  simp
  nlinarith only [congrArg (fun z : ℝ ↦ p^2 * z) (Real.sin_sq_add_cos_sq θ)]

theorem bernoulliPhase_norm_le (p θ : ℝ) :
    ‖bernoulliPhase p θ‖ ≤ Real.exp (-(p*(1-p)*(1-Real.cos θ))) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1
  rw [bernoulliPhase_norm_sq, ← Real.exp_nat_mul]
  push_cast
  linarith only [Real.add_one_le_exp (2 * -(p*(1-p)*(1-Real.cos θ)))]

theorem bernoulliProduct_norm_le {ι : Type*} [Fintype ι] (p θ : ι → ℝ) :
    ‖∏ i, bernoulliPhase (p i) (θ i)‖ ≤
      Real.exp (-∑ i, p i * (1-p i) * (1 - Real.cos (θ i))) := by
  rw [norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ bernoulliPhase_norm_le (p i) (θ i)

theorem one_sub_cos_sub_le (a b : ℝ) :
    1 - Real.cos (a-b) ≤ 2 * ((1 - Real.cos a) + (1 - Real.cos b)) := by
  rw [Real.cos_sub]
  nlinarith only [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b,
    sq_nonneg (Real.cos a - 1 + (Real.cos b - 1)), sq_nonneg (Real.sin a + Real.sin b)]

/-- Comparing the phase at two sites a fixed lag apart controls the full
cosine deficit of the block, uniformly in the count phase. -/
theorem binary_cosine_deficit_lag {L h : ℕ} (hh : h ≤ L) (t θ : ℝ) :
    ((L-h : ℕ) : ℝ) * (1 - Real.cos ((h : ℝ)*θ)) ≤
      4 * ∑ j ∈ Finset.range L, (1 - Real.cos (t + (j : ℝ)*θ)) := by
  let g (j : ℕ) : ℝ := 1 - Real.cos (t + (j : ℝ)*θ)
  have hg (j : ℕ) : 0 ≤ g j := sub_nonneg.mpr (Real.cos_le_one _)
  have hterm (j : ℕ) : 1 - Real.cos ((h : ℝ)*θ) ≤ 2 * (g (h+j) + g j) := by
    have he : t + ((h+j : ℕ) : ℝ)*θ - (t + (j : ℝ)*θ) = (h : ℝ)*θ := by push_cast; ring
    simpa only [g, he] using one_sub_cos_sub_le (t + ((h+j : ℕ) : ℝ)*θ) (t + (j : ℝ)*θ)
  have hsum := Finset.sum_le_sum (s := Finset.range (L-h)) fun j _ ↦ hterm j
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hshift : (∑ j ∈ Finset.range (L-h), g (h+j)) ≤ ∑ j ∈ Finset.range L, g j := by
    have he := Finset.sum_range_add g h (L-h)
    rw [Nat.add_sub_of_le hh] at he
    have hg₀ : 0 ≤ ∑ j ∈ Finset.range h, g j := Finset.sum_nonneg fun j _ ↦ hg j
    linarith only [he,hg₀]
  have hfirst := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le L h))
    (fun j _ _ ↦ hg j)
  change _ ≤ 4 * ∑ j ∈ Finset.range L, g j
  linarith only [hsum, hshift, hfirst]

private theorem exists_binary_lag {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ∃ h : ℕ, h ≤ L ∧ (L : ℝ)/2 ≤ ((L-h : ℕ) : ℝ) ∧
      |(h : ℝ)*θ| ≤ Real.pi ∧ min 1 ((L : ℝ)*|θ|)/3 ≤ |(h : ℝ)*θ| := by
  by_cases hlarge : 1 ≤ |θ|
  · refine ⟨1, by omega, ?_, by simpa using hθ, ?_⟩
    · rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    · simpa using (div_le_div_of_nonneg_right (min_le_left (1 : ℝ) _) (by norm_num : 0 ≤ (3 : ℝ))).trans
        ((by norm_num : (1 : ℝ)/3 ≤ 1).trans hlarge)
  by_cases hzero : θ = 0
  · refine ⟨0, Nat.zero_le _, ?_, ?_, ?_⟩
    · simp
    · simp [Real.pi_pos.le]
    · simp [hzero]
  have hu : 0 < |θ| := abs_pos.mpr hzero
  have hu₁ : |θ| ≤ 1 := (lt_of_not_ge hlarge).le
  let k := ⌊1 / |θ|⌋₊
  let h := min (L/2) k
  have hhalf : h ≤ L/2 := min_le_left _ _
  have hhL : h ≤ L := hhalf.trans (Nat.div_le_self _ _)
  have hkeep : (L : ℝ)/2 ≤ ((L-h : ℕ) : ℝ) := by
    have hh : 2*h ≤ L := by omega
    have hh' : (2 : ℝ)*h ≤ L := by exact_mod_cast hh
    rw [Nat.cast_sub hhL]
    linarith
  have hupper : (h : ℝ)*|θ| ≤ 1 := by
    have hfloor : (k : ℝ) ≤ 1 / |θ| := Nat.floor_le (by positivity)
    have hh : (h : ℝ) ≤ 1 / |θ| :=
      (show (h : ℝ) ≤ k by exact_mod_cast (show h ≤ k from min_le_right _ _)).trans hfloor
    exact (le_div_iff₀ hu).1 hh
  have hLdiv : (L : ℝ)/3 ≤ ((L/2 : ℕ) : ℝ) := by
    have h : L ≤ 3*(L/2) := by omega
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by
      have h' : (L : ℝ) ≤ 3 * (((L/2 : ℕ) : ℝ)) := by exact_mod_cast h
      simpa only [mul_comm] using h')
  have hk₁ : 1 ≤ k := (Nat.le_floor_iff (by positivity)).2 (by
    rw [Nat.cast_one]
    exact (le_div_iff₀ hu).2 (by simpa using hu₁))
  have hkfloor : 1 / |θ| / 2 ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one (1 / |θ|)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
    linarith
  have hkθ : (1 : ℝ)/2 ≤ (k : ℝ) * |θ| := by
    have he := mul_le_mul_of_nonneg_right hkfloor hu.le
    have heq : 1 / |θ| / 2 * |θ| = 1 / 2 := by field_simp [hu.ne']
    simpa only [heq] using he
  refine ⟨h, hhL, hkeep, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))]
    exact hupper.trans (by linarith [Real.one_le_pi_div_two])
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))]
    have he : (h : ℝ) = min (((L/2 : ℕ) : ℝ)) (k : ℝ) := by exact_mod_cast (rfl : h = min (L/2) k)
    rw [he, min_mul_of_nonneg _ _ hu.le]
    apply le_min
    · calc
        _ ≤ ((L : ℝ)*|θ|)/3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ = ((L : ℝ)/3)*|θ| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hLdiv hu.le
    · exact (div_le_div_of_nonneg_right (min_le_left (1 : ℝ) _) (by norm_num : 0 ≤ (3 : ℝ))).trans
        ((by norm_num : (1 : ℝ)/3 ≤ 1/2).trans hkθ)

/-- A consecutive block of phases has the uniform cosine-deficit
estimate required for the Bernoulli localization bound. -/
theorem binary_cosine_deficit_block {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ : |θ| ≤ Real.pi) (t : ℝ) :
    (1 / (36 * Real.pi^2)) * L * (min 1 ((L : ℝ)*|θ|))^2 ≤
      ∑ j ∈ Finset.range L, (1 - Real.cos (t + (j : ℝ)*θ)) := by
  obtain ⟨h, hh, hkeep, hupper, hlower⟩ := exists_binary_lag hL hθ
  have hsum := binary_cosine_deficit_lag hh t θ
  let m := min 1 ((L : ℝ)*|θ|)
  have hm : 0 ≤ m := le_min zero_le_one (by positivity)
  have hsq := pow_le_pow_left₀ (show 0 ≤ m/3 by positivity) hlower 2
  rw [sq_abs] at hsq
  have h₁ : 2 / Real.pi^2 * (m/3)^2 ≤ 1 - Real.cos ((h : ℝ)*θ) :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans
      (by linarith only [Real.cos_le_one_sub_mul_cos_sq hupper])
  have hprod := mul_le_mul hkeep h₁ (by positivity : 0 ≤ (2 / Real.pi^2) * (m/3)^2)
    (show (0 : ℝ) ≤ ((L-h : ℕ) : ℝ) by positivity)
  change (1 / (36 * Real.pi^2)) * (L : ℝ) * m^2 ≤ _
  calc
    _ = (((L : ℝ)/2) * (2 / Real.pi^2 * (m/3)^2))/4 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by
      rw [mul_comm _ (4 : ℝ)]
      exact hprod.trans hsum)


/-- A single consecutive block of Bernoulli parameters bounded away from
zero and one controls the modulus of the entire characteristic product. -/
theorem bernoulliProduct_norm_le_of_consecutive_block {N off L : ℕ}
    (hN : off+L ≤ N) (hL : 2 ≤ L) {p : ℕ → ℝ} {η θ : ℝ}
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hθ : |θ| ≤ Real.pi) (t : ℝ)
    (hp : ∀ j < N, 0 ≤ p j ∧ p j ≤ 1)
    (hblock : ∀ j ∈ Finset.Ico off (off+L), η ≤ p j ∧ p j ≤ 1-η) :
    ‖∏ j ∈ Finset.range N, bernoulliPhase (p j) (t + (j : ℝ)*θ)‖ ≤
      Real.exp (-(η*(1-η) * ((1 / (36 * Real.pi^2)) * L * (min 1 ((L : ℝ)*|θ|))^2))) := by
  let g (j : ℕ) : ℝ := 1 - Real.cos (t + (j : ℝ)*θ)
  have hg (j : ℕ) : 0 ≤ g j := sub_nonneg.mpr (Real.cos_le_one _)
  have hfac : 0 ≤ η * (1-η) := mul_nonneg hη (sub_nonneg.mpr hη₁)
  have hcos :
      (1 / (36 * Real.pi^2)) * (L : ℝ) * (min 1 ((L : ℝ)*|θ|))^2 ≤
        ∑ j ∈ Finset.Ico off (off+L), g j := by
    have hg' :
        (∑ j ∈ Finset.Ico off (off+L), g j) = ∑ j ∈ Finset.range L, g (off+j) := by
      apply Finset.sum_bij (fun j _ ↦ j-off)
      · intro j hj
        exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj).2; omega)
      · intro j hj i hi he
        have hj₀ := (Finset.mem_Ico.mp hj).1
        have hi₀ := (Finset.mem_Ico.mp hi).1
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨off+j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hj₀ := (Finset.mem_Ico.mp hj).1
        rw [show off+(j-off) = j by omega]
    rw [hg']
    have he (j : ℕ) : g (off+j) = 1 - Real.cos ((t+(off : ℝ)*θ)+(j : ℝ)*θ) := by
      dsimp [g]
      congr 2
      push_cast
      ring
    simp_rw [he]
    exact binary_cosine_deficit_block hL hθ (t+(off : ℝ)*θ)
  have hpos (j : ℕ) (hj : j ∈ Finset.range N) : 0 ≤ p j * (1-p j) * g j :=
    mul_nonneg (mul_nonneg (hp j (Finset.mem_range.mp hj)).1
      (sub_nonneg.mpr (hp j (Finset.mem_range.mp hj)).2)) (hg j)
  have hsum :
      η*(1-η) * ((1 / (36 * Real.pi^2)) * (L : ℝ) * (min 1 ((L : ℝ)*|θ|))^2) ≤
        ∑ j ∈ Finset.range N, p j*(1-p j)*g j := by
    calc
      _ ≤ η*(1-η) * ∑ j ∈ Finset.Ico off (off+L), g j := mul_le_mul_of_nonneg_left hcos hfac
      _ ≤ ∑ j ∈ Finset.Ico off (off+L), p j*(1-p j)*g j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ (hg j)
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hblock j hj).1)
          (sub_nonneg.mpr (hblock j hj).2)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hN))
        (fun j hj _ ↦ hpos j hj)
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun j _ ↦ bernoulliPhase_norm_le (p j) (t + (j : ℝ)*θ))).trans ?_
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  exact Real.exp_le_exp.mpr (neg_le_neg hsum)

end Foulkes.FixedScale
