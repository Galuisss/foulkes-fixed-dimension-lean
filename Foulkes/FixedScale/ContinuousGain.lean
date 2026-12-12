import Foulkes.FixedScale.Legendre

open MeasureTheory Set

namespace Foulkes.FixedScale

noncomputable def binaryPressureMass (D q θ : ℝ) : ℝ :=
  ∫ y in 0..D, binaryDensity (q - θ * y)

noncomputable def binaryPressureMoment (D q θ : ℝ) : ℝ :=
  ∫ y in 0..D, y * binaryDensity (q - θ * y)

theorem binaryPressure_joint_support {D q₀ q θ₀ θ : ℝ} (hD : 0 ≤ D)
    (hq₀ : q₀ < min 0 (θ₀ * D)) (hq : q < min 0 (θ * D)) :
    binaryPressure D q₀ θ₀ + binaryPressureMass D q₀ θ₀ * (q - q₀) -
      binaryPressureMoment D q₀ θ₀ * (θ - θ₀) ≤ binaryPressure D q θ := by
  let d (y : ℝ) := binaryDensity (q₀ - θ₀ * y)
  let f (y : ℝ) := binaryPotential (q₀ - θ₀ * y)
  have hf : IntervalIntegrable f volume 0 D := binaryPotential_intervalIntegrable hD hq₀
  have hd : IntervalIntegrable d volume 0 D := binaryDensity_intervalIntegrable hD hq₀
  have hzd : IntervalIntegrable (fun y ↦ y * d y) volume 0 D :=
    hd.continuousOn_mul continuous_id.continuousOn
  have hi : IntervalIntegrable (fun y ↦ f y + d y * (q - q₀) - (y * d y) * (θ - θ₀))
      volume 0 D := (hf.add (hd.mul_const (q - q₀))).sub (hzd.mul_const (θ - θ₀))
  have h := intervalIntegral.integral_mono_on hD hi
    (binaryPotential_intervalIntegrable hD hq) (fun y hy ↦ by
      have h := binaryPotential_support (pressure_argument_neg hq₀ hy) (pressure_argument_neg hq hy)
      dsimp [f, d]
      linarith only [h])
  rw [intervalIntegral.integral_sub
      (f := fun y ↦ f y + d y * (q - q₀)) (g := fun y ↦ (y * d y) * (θ - θ₀))
      (hf.add (hd.mul_const (q - q₀))) (hzd.mul_const (θ - θ₀)),
    intervalIntegral.integral_add (f := f) (g := fun y ↦ d y * (q - q₀))
      hf (hd.mul_const (q - q₀)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at h
  exact h

theorem logColorAction_le_pressure {D q θ h : ℝ} (hD : 0 < D) (hh : 0 ≤ h)
    (hq : q < min 0 (θ * D)) :
    logColorAction (thetaLog θ) D h ≤ binaryPressure D q θ - h * q := by
  rcases hh.eq_or_lt with he | hp
  · rw [← he, zero_mul, sub_zero, logColorAction, intervalIntegral.integral_same]
    exact intervalIntegral.integral_nonneg hD.le fun y hy ↦
      binaryPotential_nonneg (pressure_argument_neg hq hy)
  · rw [← binaryLegendre_eq_logColorAction hD hp]
    exact binaryPressure_saddle_min hD hp q hq

theorem logColorAction_eq_at_mass {D q θ h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (hq : q < min 0 (θ * D)) (hmass : binaryPressureMass D q θ = h) :
    logColorAction (thetaLog θ) D h = binaryPressure D q θ - h * q := by
  apply le_antisymm (logColorAction_le_pressure hD hh.le hq)
  rw [← binaryLegendre_eq_logColorAction hD hh]
  exact binaryPressure_min_of_mass hD.le hq hmass _ (thetaSaddle_admissible hD hh)

theorem logColorAction_support_in_theta {D q θ₀ θ h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (hq : q < min 0 (θ₀ * D)) (hmass : binaryPressureMass D q θ₀ = h) :
    (binaryPressure D q θ₀ - h * q) - binaryPressureMoment D q θ₀ * (θ - θ₀) ≤
      logColorAction (thetaLog θ) D h := by
  rw [← binaryLegendre_eq_logColorAction hD hh, binaryLegendre]
  have hs := binaryPressure_joint_support hD.le hq (thetaSaddle_admissible (θ := θ) hD hh)
  rw [hmass] at hs
  linarith only [hs]

noncomputable def pressureWithMasses {ι : Type*} (D θ σ h₀ q₀ : ℝ) (h q : ι → ℝ) : ℝ :=
  binaryPressure D q₀ θ - h₀ * q₀ +
    (∑' i, (binaryPressure D (q i) θ - h i * q i)) + θ * σ

/-- At the source saddle the moment constraint allows the dual action to be
evaluated at any common tilt. This holds for summable families of colors. -/
theorem source_pressure_le_action {ι : Type*} {D θ₀ θ σ h₀ q₀ : ℝ} {h q : ι → ℝ}
    (hD : 0 < D) (hh₀ : 0 < h₀) (hh : ∀ i, 0 < h i)
    (hq₀ : q₀ < min 0 (θ₀ * D)) (hq : ∀ i, q i < min 0 (θ₀ * D))
    (hm₀ : binaryPressureMass D q₀ θ₀ = h₀)
    (hm : ∀ i, binaryPressureMass D (q i) θ₀ = h i)
    (hσ : HasSum (fun i ↦ binaryPressureMoment D (q i) θ₀)
      (σ - binaryPressureMoment D q₀ θ₀))
    (hs : Summable (fun i ↦ binaryPressure D (q i) θ₀ - h i * q i))
    (ht : Summable (fun i ↦ logColorAction (thetaLog θ) D (h i))) :
    pressureWithMasses D θ₀ σ h₀ q₀ h q ≤
      logColorAction (thetaLog θ) D h₀ + (∑' i, logColorAction (thetaLog θ) D (h i)) + θ * σ := by
  have hc₀ := logColorAction_support_in_theta (θ := θ) hD hh₀ hq₀ hm₀
  have hc (i : ι) := logColorAction_support_in_theta (θ := θ) hD (hh i) (hq i) (hm i)
  have hsub : Summable (fun i ↦ binaryPressure D (q i) θ₀ - h i * q i -
      binaryPressureMoment D (q i) θ₀ * (θ - θ₀)) :=
    hs.sub (hσ.summable.mul_right _)
  have htsum := hsub.tsum_le_tsum hc ht
  rw [hs.tsum_sub (hσ.summable.mul_right _), tsum_mul_right, hσ.tsum_eq] at htsum
  unfold pressureWithMasses
  linarith only [hc₀, htsum]

theorem action_le_target_pressure {ι : Type*} {D θ σ h₀ q₀ : ℝ} {h q : ι → ℝ}
    (hD : 0 < D) (hh₀ : 0 ≤ h₀) (hh : ∀ i, 0 ≤ h i)
    (hq₀ : q₀ < min 0 (θ * D)) (hq : ∀ i, q i < min 0 (θ * D))
    (hJ : Summable (fun i ↦ logColorAction (thetaLog θ) D (h i)))
    (ht : Summable (fun i ↦ binaryPressure D (q i) θ - h i * q i)) :
    logColorAction (thetaLog θ) D h₀ + (∑' i, logColorAction (thetaLog θ) D (h i)) + θ * σ ≤
      pressureWithMasses D θ σ h₀ q₀ h q := by
  have h₀ := logColorAction_le_pressure hD hh₀ hq₀
  have h := hJ.tsum_le_tsum (fun i ↦ logColorAction_le_pressure hD (hh i) (hq i)) ht
  unfold pressureWithMasses
  linarith only [h₀, h]

/-- Positive colors retain their masses, while the zero color absorbs the
new total mass. Source stationarity and target feasibility then give the
quantitative continuous pressure comparison. -/
theorem continuous_pressure_gain {ι : Type*} {h qs qt : ι → ℝ}
    {s β θs θt C Θ σ qs₀ qt₀ : ℝ}
    (hh : HasSum h s) (hp : ∀ i, 0 < h i)
    (hβ : 1 ≤ β) (hC : β ≤ C) (hs : s < 1) (hθt : |θt| ≤ Θ)
    (hqs₀ : qs₀ < min 0 (θs * β)) (hqs : ∀ i, qs i < min 0 (θs * β))
    (hqt₀ : qt₀ < min 0 (θt * 1)) (hqt : ∀ i, qt i < min 0 (θt * 1))
    (hm₀ : binaryPressureMass β qs₀ θs = 1 - s)
    (hm : ∀ i, binaryPressureMass β (qs i) θs = h i)
    (hσ : HasSum (fun i ↦ binaryPressureMoment β (qs i) θs)
      (σ - binaryPressureMoment β qs₀ θs))
    (hsource : Summable (fun i ↦ binaryPressure β (qs i) θs - h i * qs i))
    (htarget : Summable (fun i ↦ binaryPressure 1 (qt i) θt - h i * qt i))
    (hJ₁ : Summable (fun i ↦ logColorAction (thetaLog θt) 1 (h i)))
    (hJβ : Summable (fun i ↦ logColorAction (thetaLog θt) β (h i))) :
    (Real.exp (-3 * (Θ * (C + 1))) / (C + 1)^2) * (β - 1) * s^2 / 2 ≤
      pressureWithMasses 1 θt σ (β - s) qt₀ h qt -
        pressureWithMasses β θs σ (1 - s) qs₀ h qs := by
  have hsource' := source_pressure_le_action (zero_lt_one.trans_le hβ) (sub_pos.mpr hs) hp
    hqs₀ hqs hm₀ hm hσ hsource hJβ
  have htarget' := action_le_target_pressure (σ := σ) zero_lt_one
    (sub_nonneg.mpr (hs.le.trans hβ)) (fun i ↦ (hp i).le) hqt₀ hqt hJ₁ htarget
  have hJ := thetaColorAction_total_gain hh (fun i ↦ (hp i).le) hβ hC hs hθt hJ₁ hJβ
  linarith only [hsource', htarget', hJ]


/-- The total and color moment constraints identify the mass-subtracted
pressure with the usual objective in the common affine parameters. -/
theorem pressureWithMasses_eq_affine {ι τ : Type*} [Fintype τ]
    {D θ σ h₀ u s N : ℝ} {h : ι → ℝ} {ω c : τ → ℝ} {α : ι → τ → ℝ}
    (hs : HasSum h s) (hN : h₀ + s = N)
    (hcolor : ∀ j, HasSum (fun i ↦ h i * α i j) (c j))
    (hpressure : Summable (fun i ↦ binaryPressure D (u + ∑ j, ω j * α i j) θ)) :
    pressureWithMasses D θ σ h₀ u h (fun i ↦ u + ∑ j, ω j * α i j) =
      binaryPressure D u θ + (∑' i, binaryPressure D (u + ∑ j, ω j * α i j) θ)
        - N * u - (∑ j, ω j * c j) + θ * σ := by
  have hc : HasSum (fun i ↦ ∑ j, ω j * (h i * α i j)) (∑ j, ω j * c j) :=
    hasSum_sum (fun j _ ↦ (hcolor j).mul_left (ω j))
  have hm : HasSum (fun i ↦ h i * (u + ∑ j, ω j * α i j)) (s * u + ∑ j, ω j * c j) := by
    convert (hs.mul_right u).add hc using 1
    ext i
    simp only [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  unfold pressureWithMasses
  rw [hpressure.tsum_sub hm.summable, hm.tsum_eq, ← hN]
  ring

open Filter Topology

/-- An order-(b-a) continuous pressure gain gives the multiplicity-ratio gain
when the saddle corrections are bounded and vanish on bounded-gap subsequences. -/
theorem eventual_exponential_gain_from_pressure {F Q a b β s source target e : ℕ → ℝ}
    {κ smin : ℝ} (hκ : 0 < κ) (hsmin : 0 < smin)
    (hdata : ∀ᶠ n in atTop, 0 ≤ a n ∧ β n * a n = b n ∧
      1 ≤ β n ∧ smin ≤ s n ∧ 1 ≤ b n - a n)
    (hpressure : ∀ᶠ n in atTop, κ * (β n - 1) * (s n)^2 / 2 ≤ target n - source n)
    (her : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, e n ≤ K)
    (hsmall : ∀ φ : ℕ → ℕ, StrictMono φ →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, b (φ n) - a (φ n) ≤ B) →
        Tendsto (e ∘ φ) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < F n ∧ 0 < Q n)
    (hlog : ∀ᶠ n in atTop,
      a n * (target n - source n) - e n ≤ Real.log (Q n) - Real.log (F n)) :
    ∀ᶠ n in atTop, 0 < F n ∧ Real.exp ((κ * smin^2 / 4) * (b n - a n)) ≤ Q n / F n := by
  have hc : 0 < κ * smin^2 / 2 := by positivity
  have hgap := hdata.mono fun _ hn ↦ hn.2.2.2.2
  have hlower : ∀ᶠ n in atTop,
      (κ * smin^2 / 2) * (b n - a n) - e n ≤ Real.log (Q n) - Real.log (F n) := by
    filter_upwards [hdata, hpressure, hlog] with n hd hp hl
    obtain ⟨ha, hab, hβ, hs, -⟩ := hd
    have he : a n * (β n - 1) = b n - a n := by nlinarith only [hab]
    have h := pow_le_pow_left₀ hsmin.le hs 2
    calc
      _ = a n * (κ * (β n - 1) * smin^2 / 2) - e n := by rw [← he]; ring
      _ ≤ a n * (κ * (β n - 1) * (s n)^2 / 2) - e n := by
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
            (mul_nonneg hκ.le (sub_nonneg.mpr hβ))) (by norm_num)) ha) _
      _ ≤ _ := (sub_le_sub_right (mul_le_mul_of_nonneg_left hp ha) _).trans hl
  have h := eventually_exponential_gain hc hgap her hsmall hpos hlower
  have heq : κ * smin^2 / 2 / 2 = κ * smin^2 / 4 := by ring
  rwa [heq] at h

end Foulkes.FixedScale
