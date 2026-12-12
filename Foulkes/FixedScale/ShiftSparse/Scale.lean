import Foulkes.FixedScale.ShiftSparse.Geometry

namespace Foulkes.FixedScale.Spatial

open Finset Filter Topology

noncomputable section

/-- Relative comparison of the implicit spatial scales. -/
theorem Scale.rel_le {k : ℕ} {w p : Fin k → ℝ} {R Q c : ℝ}
    (hw : Scale w R) (hp : Scale p Q) (hc : 1 ≤ c) (hn : ∀ i, 0 ≤ p i)
    (hle : ∀ i, w i ≤ c*p i) : R ≤ c*Q := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  by_contra! he
  have ht (i : Fin k) : w i/R ≤ p i/Q := by
    calc
      _ ≤ (c*p i)/R := div_le_div_of_nonneg_right (hle i) hw.pos.le
      _ ≤ (c*p i)/(c*Q) := div_le_div_of_nonneg_left (mul_nonneg hc'.le (hn i))
        (mul_pos hc' hp.pos) he.le
      _ = _ := mul_div_mul_left _ _ hc'.ne'
  have hx : sizeProduct w R ≤ sizeProduct p Q := prod_le_prod₀
    (fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) (fun i _ ↦ max_le_max_left _ (ht i))
  rw [← hw.eq,← hp.eq] at hx
  exact he.not_ge (hx.trans (le_mul_of_one_le_left hp.pos.le hc))

theorem Scale.head_ratio_ge_one {r : ℕ} {w : Fin (r+2) → ℝ} {R : ℝ}
    (h : Scale w R) (hw : Antitone w) (h₀ : 1 ≤ w 0) : 1 ≤ w 0/R := by
  by_contra! he
  have h₁ : sizeProduct w R = 1 := by
    unfold sizeProduct
    apply prod_eq_one
    intro i _
    exact max_eq_left ((div_le_div_of_nonneg_right (hw (Fin.zero_le i)) h.pos.le).trans he.le)
  have hR : R = 1 := h.eq.trans h₁
  rw [hR,div_one] at he
  exact he.not_ge h₀

theorem Scale.head_ratio_power {r : ℕ} {w : Fin (r+2) → ℝ} {R : ℝ}
    (h : Scale w R) (hw : Antitone w) (h₀ : 1 ≤ w 0) : w 0 ≤ (w 0/R)^(r+3) := by
  have hA := h.head_ratio_ge_one hw h₀
  have hR : R ≤ (w 0/R)^(r+2) := h.eq.trans_le (by
    unfold sizeProduct
    refine (prod_le_prod₀ (g:=fun _ ↦ w 0/R) (fun _ _ ↦ zero_le_one.trans (le_max_left _ _))
      (fun i _ ↦ max_le hA (div_le_div_of_nonneg_right (hw (Fin.zero_le i)) h.pos.le))).trans_eq ?_
    simp only [prod_const,card_univ,Fintype.card_fin])
  have ht := mul_le_mul_of_nonneg_right hR (zero_le_one.trans hA)
  rw [mul_comm R,div_mul_cancel₀ _ h.pos.ne',← pow_succ] at ht
  exact ht

theorem Scale.first_two {r : ℕ} {w : Fin (r+2) → ℝ} {R : ℝ}
    (h : Scale w R) (h₁ : 0 ≤ w 1) : (w 0/R)*(w 1/R) ≤ R := by
  refine le_trans ?_ h.eq.symm.le
  unfold sizeProduct
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  have he : (0 : Fin (r+1)).succ = (1 : Fin (r+2)) := by ext; simp
  rw [he,← mul_assoc]
  refine le_trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (div_nonneg h₁ h.pos.le)
    (zero_le_one.trans (le_max_left _ _))) (le_mul_of_one_le_right ?_ ?_)
  · exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (le_max_left _ _))
  · exact one_le_prod₀ fun _ _ ↦ le_max_left _ _

theorem configuration_third_sq_le_scale_cube {r : ℕ} (x : Configuration r) :
    (x.k:ℝ)^2 ≤ x.scale^3 := by
  have h := configuration_scale x
  have hw : (x.k:ℝ) ≤ x.second := by
    exact_mod_cast (x.sorted (show (0:Fin (r+2)).succ ≤ (1:Fin (r+2)).succ from
      Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))
  have he := h.first_two (Nat.cast_nonneg _)
  change ((x.second:ℝ)/x.scale)*((x.k:ℝ)/x.scale) ≤ x.scale at he
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw h.pos.le)
    (div_nonneg (show 0 ≤ x.k by exact Nat.cast_nonneg _) h.pos.le)
  have ht := hu.trans he
  rw [← mul_div_mul_comm,div_le_iff₀ (mul_pos h.pos h.pos)] at ht
  nlinarith only [ht]

/-- A continuous positive scale along any nonnegative one-coordinate lift. -/
def liftScale {r : ℕ} (w : Fin (r+2) → ℝ) (i : Fin (r+2)) (x : ℝ) : ℝ :=
  Classical.choose (scale_exists (w:=fun j ↦ max 1 (lift w i (max 0 x) j))
    (fun _ ↦ zero_le_one.trans (le_max_left _ _)))

private theorem liftScale_nonneg_input {r : ℕ} {w : Fin (r+2) → ℝ} (hw : ∀ i, 1 ≤ w i)
    (i : Fin (r+2)) (x : ℝ) (j : Fin (r+2)) : 1 ≤ lift w i (max 0 x) j := by
  unfold lift
  split_ifs
  · exact (hw j).trans (le_add_of_nonneg_right (le_max_left _ _))
  · simpa using hw j

theorem liftScale_spec {r : ℕ} {w : Fin (r+2) → ℝ} (hw : ∀ i, 1 ≤ w i) (i : Fin (r+2)) (x : ℝ) :
    Scale (lift w i (max 0 x)) (liftScale w i x) := by
  unfold liftScale
  have he (j : Fin (r+2)) := max_eq_right (liftScale_nonneg_input hw i x j)
  simpa only [he] using
    (Classical.choose_spec (scale_exists (w:=fun j ↦ max 1 (lift w i (max 0 x) j))
      (fun _ ↦ zero_le_one.trans (le_max_left _ _))))

theorem liftScale_spec_of_nonneg {r : ℕ} {w : Fin (r+2) → ℝ} (hw : ∀ i, 1 ≤ w i)
    (i : Fin (r+2)) {x : ℝ} (hx : 0 ≤ x) : Scale (lift w i x) (liftScale w i x) := by
  simpa only [max_eq_right hx] using liftScale_spec hw i x

private theorem liftScale_bound {r : ℕ} {w : Fin (r+2) → ℝ} (hw : ∀ i, 1 ≤ w i)
    (i : Fin (r+2)) (x y : ℝ) : liftScale w i x ≤ (1+|x-y|)*liftScale w i y := by
  apply (liftScale_spec hw i x).rel_le (liftScale_spec hw i y)
    (le_add_of_nonneg_right (abs_nonneg _)) (fun j ↦ zero_le_one.trans (liftScale_nonneg_input hw i y j))
  intro j
  have ht : max 0 x ≤ max 0 y+|x-y| := max_le
    (add_nonneg (le_max_left _ _) (abs_nonneg _)) (by linarith only [le_abs_self (x-y),le_max_right 0 y])
  have hu : lift w i (max 0 x) j ≤ lift w i (max 0 y) j+|x-y| := by
    unfold lift
    split_ifs
    · linarith only [ht]
    · linarith only [abs_nonneg (x-y)]
  have he := mul_nonneg (abs_nonneg (x-y)) (sub_nonneg.mpr (liftScale_nonneg_input hw i y j))
  exact hu.trans (by nlinarith only [he])

theorem continuous_liftScale {r : ℕ} {w : Fin (r+2) → ℝ} (hw : ∀ i, 1 ≤ w i) (i : Fin (r+2)) :
    Continuous (liftScale w i) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hu : Continuous (fun x : ℝ ↦ (1+|x-y|)*liftScale w i y) := by fun_prop
  have hl : Continuous (fun x : ℝ ↦ liftScale w i y/(1+|x-y|)) := by
    refine continuous_const.div (by fun_prop) fun x ↦ ?_
    positivity
  have h₁ : Tendsto (fun x : ℝ ↦ liftScale w i y/(1+|x-y|)) (𝓝 y) (𝓝 (liftScale w i y)) := by
    simpa only [sub_self,abs_zero,add_zero,div_one] using (hl.continuousAt (x:=y)).tendsto
  have h₂ : Tendsto (fun x : ℝ ↦ (1+|x-y|)*liftScale w i y) (𝓝 y) (𝓝 (liftScale w i y)) := by
    simpa only [sub_self,abs_zero,add_zero,one_mul] using (hu.continuousAt (x:=y)).tendsto
  exact h₁.squeeze h₂ (fun x ↦ (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm,abs_sub_comm]; exact liftScale_bound hw i y x)) (fun x ↦ liftScale_bound hw i x y)

end
end Foulkes.FixedScale.Spatial
