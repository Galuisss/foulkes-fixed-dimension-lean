import Foulkes.Transition.EmptyLocal.WallError
import Foulkes.Transition.EmptyLocal.SpatialInversion

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Equiv Spatial Spatial.Sample Walls MeasureTheory
open scoped Classical
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

def spanAt (ν b : Fin (r+2) → ℝ) : ℝ :=
  ∏ e ∈ edges r true, exp (ν e.1)*b e.2

private theorem spanAt_pos (ν : Fin (r+2) → ℝ) {b : Fin (r+2) → ℝ} (hb : ∀ i, 0 < b i) :
    0 < spanAt ν b := prod_pos fun e _ => mul_pos (exp_pos _) (hb e.2)

private def closeAt (ν b : Fin (r+2) → ℝ) (R : ℝ) :=
  (edges r true).filter (fun e => dividedGap ν b e ≤ R)

private theorem compensateAt {ν b : Fin (r+2) → ℝ} (hν : StrictAnti ν)
    (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i ≤ 1) {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1) :
    spanAt ν b * (∏ e ∈ closeAt ν b R, dividedGap ν b e/R) ≤
      (2/R)^wallDegree r * weylAt ν := by
  let sm (e : Fin (r+2) × Fin (r+2)) := min R (dividedGap ν b e)
  have he : (∏ e ∈ closeAt ν b R, dividedGap ν b e/R) =
      ∏ e ∈ edges r true, sm e/R := by
    rw [closeAt,prod_filter]
    apply prod_congr rfl
    intro e _
    by_cases h : dividedGap ν b e ≤ R
    · simp only [h,ite_true,sm,min_eq_right h]
    · simp [h,sm,min_eq_left (le_of_not_ge h),hR.ne']
  rw [he,spanAt,← prod_mul_distrib,weylAt,← edges_prod,wallDegree,← prod_const,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro e he
    have h := (edge_mem.mp he).1
    have hm : 0 ≤ sm e := (lt_min hR (div_pos (sub_pos.mpr (hν h)) (hb e.2))).le
    exact mul_nonneg (mul_nonneg (exp_pos _).le (hb _).le) (div_nonneg hm hR.le)
  · intro e he
    have hi := (edge_mem.mp he).1
    have hsm : 0 ≤ sm e := (lt_min hR (div_pos (sub_pos.mpr (hν hi)) (hb e.2))).le
    have h₁ : sm e * b e.2 ≤ ν e.1-ν e.2 := (le_div_iff₀ (hb e.2)).mp (min_le_right _ _)
    have h₂ : sm e * b e.2 ≤ 1 :=
      (mul_le_of_le_one_right hsm (hb₁ e.2)).trans ((min_le_left _ _).trans hR')
    have hgap : 0 ≤ exp (ν e.1)-exp (ν e.2) := sub_nonneg.mpr (exp_le_exp.mpr (hν hi).le)
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (ν e.1-ν e.2)) (exp_pos (ν e.2)).le
    rw [← exp_add,show ν e.2+(ν e.1-ν e.2) = ν e.1 by ring] at he
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hR.le
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (exp_pos (ν e.2)).le,
      mul_le_mul_of_nonneg_left h₂ hgap,he]

/-- Divide the alternating error at the actual mixed saddle using the
reference spatial widths to set the complex disk radii. -/
theorem wall_divisionAt {ν b : Fin (r+2) → ℝ}
    (hν : StrictAnti ν) (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i ≤ 1) (hbmono : Monotone b)
    (G : Subgroup (Perm (Fin (r+2)))) {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 0 ≤ A)
    (hs : ∀ i j, i < j → dividedGap ν b (i,j) ≤ δ → swap i j ∈ G)
    (f : (Fin (r+2) → ℂ) → ℂ)
    (hf : ∀ σ : G, ∀ p ∈ disk (ν ∘ σ.val) (b ∘ σ.val) δ, DifferentiableAt ℂ f p)
    (hbound : ∀ σ : G, ∀ p ∈ disk (ν ∘ σ.val) (b ∘ σ.val) δ, ‖f p‖ ≤ A*spanAt ν b) :
    ‖alternating G f (base ν) / ((Fintype.card G:ℂ)*(weylAt ν:ℂ))‖ ≤
      A*(2/radius r δ)^wallDegree r := by
  have hR := radius_pos r hδ
  have hδ₁ := radius_le r hδ
  have hc : 0 < (Fintype.card G:ℝ) := by positivity
  have he := adaptive_divide hb hbmono (closeAt ν b (radius r δ)) G hδ
    (mul_nonneg hA (spanAt_pos ν hb).le) (fun e he => by
      have hh := mem_filter.mp he
      have hi := (edge_mem.mp hh.1).1
      exact ⟨hi,hν hi,hh.2,hs _ _ hi (hh.2.trans hδ₁)⟩) f hf hbound
  have hw := weylAt_pos hν
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,norm_eq_abs,abs_of_pos hw,
    div_le_iff₀ (mul_pos hc hw)]
  refine he.trans ?_
  have ht := compensateAt hν hb hb₁ hR (hδ₁.trans hδ')
  unfold radius at *
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hc.le hA)]

/-- Integrate the complex disk error after full Weyl cancellation at the mixed saddle. -/
theorem norm_integral_wallErrorAt_le (x : Sample r) (ν : Fin (r+2) → ℝ) (hν : StrictAnti ν) (G : Subgroup (Perm (Fin (r+2))))
    (E : Phases r → (Fin (r+2) → ℂ) → ℂ) (K : Phases r → ℂ)
    (hOrbit : WallOrbitWith x ν (weylAt ν) G E K)
    (hOutside : ∀ v ∉ x.inversionDomain false, K v = 0) (hK : Integrable K)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 ≤ ε)
    (hs : ∀ i j, i < j →
      dividedGap ν (slack x.z.v) (i,j) ≤ δ → swap i j ∈ G)
    (hDisk : ∀ v ∈ x.inversionDomain false, ∀ σ : G,
      ∀ p ∈ disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        DifferentiableAt ℂ (E v) p ∧
          ‖E v p‖ ≤ (ε/(1+‖v‖^2)^((r+3)+wallDegree r))*spanAt ν (slack x.z.v)) :
    ‖∫ v, K v‖ ≤ ε*wallCost r δ := by
  let C := ε*(2/radius r δ)^wallDegree r
  have hrad := radius_pos r hδ
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (v : Phases r) : ‖wallErrorWith x ν (weylAt ν) G E v‖ ≤ C/(1+‖v‖^2)^(r+3) := by
    let H := 1+‖v‖^2
    have hH : 0 < H := by unfold H; positivity
    have hH₁ : 1 ≤ H := le_add_of_nonneg_right (sq_nonneg _)
    have hR := div_pos hδ hH
    have hR' := div_le_self hδ.le hH₁
    by_cases hv : v ∈ x.inversionDomain false
    · rw [wallErrorWith,Set.indicator_of_mem hv]
      refine (wall_divisionAt hν (slack_pos x.z.neg)
        (fun i => sub_le_self _ (exp_pos _).le) x.slack_mono G hR (hR'.trans hδ')
        (A:=ε/H^((r+3)+wallDegree r)) (by positivity)
        (fun i j hij hh => hs i j hij (hh.trans hR')) (E v) (fun σ p hp => (hDisk v hv σ p hp).1)
        (fun σ p hp => (hDisk v hv σ p hp).2)).trans_eq ?_
      have he : 2/radius r (δ/H) = (2/radius r δ)*H := by
        unfold radius
        field_simp [hH.ne',hδ.ne']
      rw [he]
      unfold C
      change ε / H^((r+3)+wallDegree r) * ((2/radius r δ)*H)^wallDegree r =
        ε * (2/radius r δ)^wallDegree r / H^(r+3)
      rw [mul_pow,pow_add]
      field_simp [hH.ne',hrad.ne']
    rw [wallErrorWith,Set.indicator_of_notMem hv,norm_zero]
    exact div_nonneg hC (pow_nonneg hH.le _)
  rw [← (integral_wallErrorWith x ν (weylAt ν) G E K hOrbit hOutside hK).2]
  refine (norm_integral_le_of_norm_le (integrable_weight (r:=r) C (N:=r+3) (by omega))
    (ae_of_all _ hb)).trans_eq ?_
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul]
  unfold C wallCost
  simp_rw [div_eq_mul_inv,one_mul]
  ring

end
end Foulkes.FixedScale.Transition.EmptyLocal
