import Foulkes.FixedScale.RolleProduct
import Foulkes.FixedScale.GapDirection

namespace Foulkes.FixedScale
open Set Filter Topology
noncomputable section

variable {r : ℕ}

def gapProduct (P : Finset (Fin r × Fin r)) (x : Fin r → ℝ) : ℝ :=
  ∏ p ∈ P, (x p.1 - x p.2)

def along (f : (Fin r → ℝ) → ℝ) (x v : Fin r → ℝ) (t : ℝ) : ℝ :=
  f (fun i => x i + t*v i)

/-- Division by all within-group gaps at once. The loss is independent
of the smallest gap. The derivative bound is on univariate restrictions
in uniformly bounded directions. -/
theorem wall_estimate {M B : ℝ} (hB : 0 ≤ B)
    (x : Fin r → ℝ) (P : Finset (Fin r × Fin r))
    (hP : ∀ p ∈ P, p.1 < p.2 ∧ x p.2 < x p.1 ∧ x p.1-x p.2 ≤ B)
    (f : (Fin r → ℝ) → ℝ)
    (hzero : ∀ p ∈ P, ∀ y : Fin r → ℝ, y p.1 = y p.2 → f y = 0)
    (hd : ∀ v : Fin r → ℝ, (∀ i, |v i| ≤ 3^r) → ∀ j < P.card,
      ∀ t ∈ Icc (0:ℝ) B, DifferentiableAt ℝ (iteratedDeriv j (along f x v)) t)
    (hM : ∀ v : Fin r → ℝ, (∀ i, |v i| ≤ 3^r) → ∀ t ∈ Icc (0:ℝ) B,
      |iteratedDeriv P.card (along f x v) t| ≤ M) :
    |f x| ≤ M * gapProduct P x := by
  classical
  obtain ⟨v,hv,hsep,hinj⟩ := exists_gap_direction x P
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
  let z (p : Fin r × Fin r) := (x p.1-x p.2)/(v p.2-v p.1)
  have hc : (P.image z).card = P.card := Finset.card_image_of_injOn hinj
  have hp (p) (h : p ∈ P) : 0 < z p ∧ z p ≤ x p.1-x p.2 := by
    have hx := sub_pos.mpr (hP p h).2.1
    exact ⟨div_pos hx (zero_lt_one.trans_le (hsep p h)),
      div_le_self hx.le (hsep p h)⟩
  have hz : ∀ t ∈ P.image z, 0 < t ∧ t ≤ B ∧ along f x v t = 0 := by
    intro t ht
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨(hp p h).1,(hp p h).2.trans (hP p h).2.2,hzero p h _ ?_⟩
    have he : z p * (v p.2 - v p.1) = x p.1 - x p.2 :=
      div_mul_cancel₀ _ (zero_lt_one.trans_le (hsep p h)).ne'
    linarith only [he]
  have h := rolle_finset (P.image z) hB hz (by rw [hc]; exact hd v hv)
    (by rw [hc]; exact hM v hv)
  rw [Finset.prod_image hinj] at h
  have h₀ : 0 ≤ M := (abs_nonneg _).trans (hM v hv 0 ⟨le_rfl,hB⟩)
  have hprod : ∏ p ∈ P, z p ≤ gapProduct P x :=
    Finset.prod_le_prod₀ (fun p h => (hp p h).1.le) (fun p h => (hp p h).2)
  simpa [along] using h.trans (mul_le_mul_of_nonneg_left hprod h₀)

/-- Relative error control, including sequences with vanishing lattice gaps. -/
theorem relative_wall_error (P : Finset (Fin r × Fin r)) {B : ℝ} (hB : 0 ≤ B)
    (x : ℕ → Fin r → ℝ) (f : ℕ → (Fin r → ℝ) → ℝ) (M : ℕ → ℝ)
    (hP : ∀ᶠ n in atTop, ∀ p ∈ P,
      p.1 < p.2 ∧ x n p.2 < x n p.1 ∧ x n p.1-x n p.2 ≤ B)
    (hzero : ∀ᶠ n in atTop, ∀ p ∈ P, ∀ y : Fin r → ℝ, y p.1 = y p.2 → f n y = 0)
    (hd : ∀ᶠ n in atTop, ∀ v : Fin r → ℝ, (∀ i, |v i| ≤ 3^r) → ∀ j < P.card,
      ∀ t ∈ Icc (0:ℝ) B, DifferentiableAt ℝ (iteratedDeriv j (along (f n) (x n) v)) t)
    (hM : ∀ᶠ n in atTop, ∀ v : Fin r → ℝ, (∀ i, |v i| ≤ 3^r) → ∀ t ∈ Icc (0:ℝ) B,
      |iteratedDeriv P.card (along (f n) (x n) v) t| ≤ M n)
    (hlim : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun n => f n (x n) / gapProduct P (x n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hP,hzero,hd,hM] with n hp hz hd' hm
  have hpos : 0 < gapProduct P (x n) := Finset.prod_pos fun i hi => sub_pos.mpr (hp i hi).2.1
  rw [Real.norm_eq_abs, abs_div,abs_of_pos hpos]
  exact (div_le_iff₀ hpos).2 (wall_estimate hB (x n) P hp (f n) hz hd' hm)

end
end Foulkes.FixedScale
