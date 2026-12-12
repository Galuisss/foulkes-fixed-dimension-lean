import Foulkes.Transition.ColorShell
import Mathlib.Topology.Order.MonotoneConvergence

namespace Foulkes.FixedScale.Transition

open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The finite positive-color Euler constant, through total degree h. -/
def positiveColorConstant (q : ι → ℝ) (h : ℕ) : ℝ :=
  ∏ α ∈ colorShell ι h, (1-colorWeight q α)⁻¹

/-- The positive-color Euler constant contains all unit colors
and already has a strict extra factor at degree two. -/
theorem positiveColorConstant_gap (q : ι → ℝ) (hq : ∀ i, 0 < q i) (hq' : ∀ i, q i < 1)
    (i₀ : ι) {h : ℕ} (hh : 2 ≤ h) :
    (∏ i, (1-q i)⁻¹) * (1-q i₀^2)⁻¹ ≤ positiveColorConstant q h := by
  let es (i : ι) : ι → ℕ := Pi.single i 1
  have hex : Function.Injective es := by
    intro i j he
    by_contra hij
    have e := congrFun he i
    simp [es,Pi.single_eq_of_ne hij] at e
  let E := univ.image es
  let c : ι → ℕ := Pi.single i₀ 2
  have hc : c ∉ E := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    have e := congrFun hi i₀
    by_cases hi₀ : i = i₀
    · simp [es,c,hi₀] at e
    · have hne : i₀ ≠ i := Ne.symm hi₀
      simp [es,c,Pi.single_eq_of_ne hne] at e
  have hsub : insert c E ⊆ colorShell ι h := by
    intro α hα
    rcases mem_insert.mp hα with rfl | hα
    · exact (mem_colorShell _ _).mpr ⟨by intro h; have := congrFun h i₀; simp [c] at this,
        by simpa [c] using hh⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hα
      exact (mem_colorShell _ _).mpr ⟨by intro h; have := congrFun h i; simp [es] at this,
        by simpa [es] using (Nat.one_le_of_lt hh)⟩
  have hw (i : ι) (n : ℕ) : colorWeight q (Pi.single i n) = q i^n := by
    unfold colorWeight
    rw [prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  unfold positiveColorConstant
  calc
    _ = ∏ α ∈ insert c E, (1-colorWeight q α)⁻¹ := by
      rw [prod_insert hc, mul_comm]
      dsimp only [E]
      rw [prod_image (fun i _ j _ h => hex h)]
      simp only [es,c,hw,pow_one]
    _ ≤ _ := by
      have hge α (hα : α ∈ colorShell ι h) : 1 ≤ (1-colorWeight q α)⁻¹ := by
        have hα' := (mem_colorShell _ _).mp hα |>.1
        obtain ⟨i,hi⟩ : ∃ i, α i ≠ 0 := by
          by_contra! h
          exact hα' (funext h)
        have hαlt : colorWeight q α < 1 := by
          rw [colorWeight,← prod_erase_mul _ _ (mem_univ i)]
          have ht : (∏ j ∈ univ.erase i, q j ^ α j) ≤ 1 :=
            prod_le_one₀ (fun j _ => pow_nonneg (hq j).le _) (fun j _ => pow_le_one₀ (hq j).le (hq' j).le)
          exact (mul_le_of_le_one_left (pow_nonneg (hq i).le _) ht).trans_lt
            (pow_lt_one₀ (hq i).le (hq' i) hi)
        rw [inv_eq_one_div,le_div_iff₀ (sub_pos.mpr hαlt),one_mul]
        linarith only [colorWeight_nonneg q (fun i => (hq i).le) α]
      exact prod_le_prod_of_subset_of_one_le₀ hsub
        (fun α hα => zero_le_one.trans (hge α (hsub hα))) (fun α hα _ => hge α hα)

/-- The strict separation needed when the ratio of the two count scales
stays bounded. -/
theorem positiveColorConstant_lt_gap (q : ι → ℝ) (hq : ∀ i, 0 < q i) (hq' : ∀ i, q i < 1)
    (i₀ : ι) {h : ℕ} (hh : 2 ≤ h) :
    (∏ i, (1-q i)⁻¹) < positiveColorConstant q h := by
  apply lt_of_lt_of_le _ (positiveColorConstant_gap q hq hq' i₀ hh)
  have hprod : 0 < ∏ i, (1-q i)⁻¹ := prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr (hq' i))
  refine lt_mul_of_one_lt_right hprod ?_
  rw [inv_eq_one_div,lt_div_iff₀ (sub_pos.mpr (pow_lt_one₀ (hq i₀).le (hq' i₀) (by decide))),
    one_mul]
  nlinarith only [hq i₀]

end
end Foulkes.FixedScale.Transition
