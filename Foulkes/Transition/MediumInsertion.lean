import Foulkes.Transition.MediumLimit
import Foulkes.Transition.CountCenter

namespace Foulkes.FixedScale.Transition

open Finset Real Filter Topology
open scoped BigOperators
noncomputable section

/-- In the medium-letter regime, the scaled count limit gives a
positive lower bound for the insertion relative to the geometric width gap. -/
theorem mediumInsertion_eventually_lower_bound {r : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (q : Fin (r+1) → ℝ) (hq : ∀ i, 0 < q i) (hq' : ∀ i, q i ≤ σ^2)
    (a b : ℕ → ℕ) (v : ℕ → Fin (r+3) → ℝ) (ξ s : ℕ → ℝ)
    (hcount : Tendsto (fun n => -(v n (Fin.succ 0) * s n)) atTop (𝓝 (mediumColorLimit q)))
    (hcountRadius : Tendsto (fun n => exp (ξ n)) atTop (𝓝 1))
    (hcutRadius : Tendsto (fun n => exp (v n (Fin.succ 0))^(a n+1)) atTop (𝓝 0))
    (hcolors : ∀ i, Tendsto (fun n => colorRatios (v n) i) atTop (𝓝 (q i)))
    (hreg : ∀ᶠ n in atTop, a n < b n ∧ v n 0 = 0 ∧ v n (Fin.succ 0) < 0 ∧
        (∀ i : Fin (r+1), v n i.succ.succ < v n (Fin.succ 0)) ∧
        ξ n ≤ 0 ∧ 0 ≤ s n ∧ s n < (a n:ℝ)+1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      δ * (exp (v n (Fin.succ 0)*((a n:ℝ)-s n+1)) *
        (1-exp (v n (Fin.succ 0))^(b n-a n))/(1-exp (v n (Fin.succ 0)))) ≤
      axisLogReal (v n (Fin.succ 0)) (a n) (b n) (s n) -
        axisLogReal (v n (Fin.succ 0)) (b n) (a n) (s n) -
        (positiveCountPressure (b n) (fun i => exp (v n i.succ)) (ξ n) -
          positiveCountPressure (a n) (fun i => exp (v n i.succ)) (ξ n)) := by
  let C := ∏ i, (1-q i)⁻¹
  have hq₁ i : q i < 1 := (hq' i).trans_lt (pow_lt_one₀ hσ hσ' (by decide))
  have hC : Tendsto (fun n => ∏ i, (1-colorRatios (v n) i)⁻¹) atTop (𝓝 C) :=
    tendsto_finsetProd _ (fun i _ => ((hcolors i).const_sub 1).inv₀ (sub_pos.mpr (hq₁ i)).ne')
  have hden : Tendsto (fun n => 1-exp (ξ n)*exp (v n (Fin.succ 0))^(a n+1)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using (hcountRadius.mul hcutRadius).const_sub 1
  have hlim : Tendsto (fun n => 1+exp (ξ n)*((∏ i, (1-colorRatios (v n) i)⁻¹)-1) /
      (1-exp (ξ n)*exp (v n (Fin.succ 0))^(a n+1))) atTop (𝓝 C) := by
    simpa only [one_mul,div_one,add_sub_cancel,Pi.div_apply] using
      (((hcountRadius.mul (hC.sub_const 1)).div hden one_ne_zero).const_add 1)
  have hR : Tendsto (fun n => exp (-(v n (Fin.succ 0)*s n))) atTop (𝓝 (exp (mediumColorLimit q))) :=
    continuous_exp.continuousAt.tendsto.comp hcount
  let E := exp (mediumColorLimit q)
  have hE : 0 < E := exp_pos _
  have hC_lt : C < E := exp_mediumColorLimit_gt hσ hσ' q hq hq' (0:Fin (r+1))
  let B (n : ℕ) := 1+exp (ξ n)*((∏ i, (1-colorRatios (v n) i)⁻¹)-1) /
    (1-exp (ξ n)*exp (v n (Fin.succ 0))^(a n+1))
  have hB : Tendsto B atTop (𝓝 C) := hlim
  have hInv : Tendsto (fun n => exp (v n (Fin.succ 0)*s n)) atTop (𝓝 E⁻¹) := by
    simpa only [exp_neg,inv_inv] using hR.inv₀ hE.ne'
  have hprod := ((hInv.mul (hB.sub_const 1)).const_sub 1).sub hInv
  have hmargin : 0 < 1-E⁻¹*(C-1)-E⁻¹ := by
    rw [show 1-E⁻¹*(C-1)-E⁻¹=1-C/E by ring]
    exact sub_pos.mpr ((div_lt_one (exp_pos _)).mpr hC_lt)
  let δ := (1-E⁻¹*(C-1)-E⁻¹)/2
  have hδ : 0 < δ := half_pos hmargin
  have he := hprod.eventually_const_lt (show δ<1-E⁻¹*(C-1)-E⁻¹ by
    dsimp [δ]
    linarith only [hmargin])
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hreg,he] with n hn hn'
  obtain ⟨hab,hv,hx,hq,hξ,hs0,hs⟩ := hn
  have hl := actual_countInsertion_bound hab.le (v n) hv hx hq hξ hs0 hs
  dsimp only at hl
  have hEq :
      1-exp (v n (Fin.succ 0)*s n)*(B n-1)-exp (v n (Fin.succ 0)*s n) =
        1-exp (v n (Fin.succ 0)*s n) -
          exp (ξ n)*exp (v n (Fin.succ 0)*s n)*((∏ i, (1-colorRatios (v n) i)⁻¹)-1) /
          (1-exp (ξ n)*exp (v n (Fin.succ 0))^(a n+1)) := by unfold B; ring
  change δ < 1-exp (v n (Fin.succ 0)*s n)*(B n-1)-exp (v n (Fin.succ 0)*s n) at hn'
  rw [mul_comm δ]
  exact (mul_le_mul_of_nonneg_left (hn'.le.trans_eq hEq)
    (div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le
      (exp_lt_one_iff.mpr hx).le))) (sub_pos.mpr (exp_lt_one_iff.mpr hx)).le)).trans hl

/-- In the medium-letter regime, convergence of the scaled count
center separates the two exact pressures at every large index. -/
theorem mediumInsertion_eventually_pos {r : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (q : Fin (r+1) → ℝ) (hq : ∀ i, 0 < q i) (hq' : ∀ i, q i ≤ σ^2)
    (a b : ℕ → ℕ) (v : ℕ → Fin (r+3) → ℝ) (ξ s : ℕ → ℝ)
    (hcount : Tendsto (fun n => -(v n (Fin.succ 0) * s n)) atTop (𝓝 (mediumColorLimit q)))
    (hcountRadius : Tendsto (fun n => exp (ξ n)) atTop (𝓝 1))
    (hcutRadius : Tendsto (fun n => exp (v n (Fin.succ 0))^(a n+1)) atTop (𝓝 0))
    (hcolors : ∀ i, Tendsto (fun n => colorRatios (v n) i) atTop (𝓝 (q i)))
    (hreg : ∀ᶠ n in atTop, a n < b n ∧ v n 0 = 0 ∧ v n (Fin.succ 0) < 0 ∧
        (∀ i : Fin (r+1), v n i.succ.succ < v n (Fin.succ 0)) ∧
        ξ n ≤ 0 ∧ 0 ≤ s n ∧ s n < (a n:ℝ)+1) :
    ∀ᶠ n in atTop,
      axisLogReal (v n (Fin.succ 0)) (a n) (b n) (s n) -
        axisLogReal (v n (Fin.succ 0)) (b n) (a n) (s n) -
        (positiveCountPressure (b n) (fun i => exp (v n i.succ)) (ξ n) -
          positiveCountPressure (a n) (fun i => exp (v n i.succ)) (ξ n)) > 0 := by
  obtain ⟨δ,hδ,h⟩ := mediumInsertion_eventually_lower_bound hσ hσ' q hq hq' a b v ξ s
    hcount hcountRadius hcutRadius hcolors hreg
  filter_upwards [hreg,h] with n hreg h
  have hp := exp_lt_one_iff.mpr hreg.2.2.1
  have hab := hreg.1
  have hgap : exp (v n (Fin.succ 0))^(b n-a n) < 1 :=
    pow_lt_one₀ (exp_pos _).le hp (by omega)
  exact lt_of_lt_of_le
    (mul_pos hδ (div_pos (mul_pos (exp_pos _) (sub_pos.mpr hgap)) (sub_pos.mpr hp))) h

/-- Blending the two positive-color means preserves their common
scaled limit, even when the interpolation parameter varies. -/
theorem tendsto_interpolated_count_spacing {r : ℕ}
    (a b : ℕ → ℕ) (v θ ξ s : ℕ → ℝ) (u : ℕ → Fin (r+2) → ℝ) {C : ℝ}
    (h₀ : Tendsto (fun n => (-v n)*positiveCountMean (a n) (u n) (ξ n)) atTop (𝓝 C))
    (h₁ : Tendsto (fun n => (-v n)*positiveCountMean (b n) (u n) (ξ n)) atTop (𝓝 C))
    (hθ : ∀ᶠ n in atTop, 0 ≤ θ n ∧ θ n ≤ 1)
    (hs : ∀ᶠ n in atTop, s n = interpolatedCountMean (a n) (b n) (u n) (θ n) (ξ n)) :
    Tendsto (fun n => -(v n*s n)) atTop (𝓝 C) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g:=fun n => min ((-v n)*positiveCountMean (a n) (u n) (ξ n))
      ((-v n)*positiveCountMean (b n) (u n) (ξ n)))
    (h:=fun n => max ((-v n)*positiveCountMean (a n) (u n) (ξ n))
      ((-v n)*positiveCountMean (b n) (u n) (ξ n)))
  · simpa only [min_self] using h₀.min h₁
  · simpa only [max_self] using h₀.max h₁
  · filter_upwards [hθ,hs] with n hn hsn
    rw [hsn,interpolatedCountMean,← neg_mul,mul_add,mul_left_comm (-v n) (1-θ n),
      mul_left_comm (-v n) (θ n)]
    let A := (-v n)*positiveCountMean (a n) (u n) (ξ n)
    let B := (-v n)*positiveCountMean (b n) (u n) (ξ n)
    change min A B ≤ (1-θ n)*A+θ n*B
    calc
      _ = (1-θ n)*min A B+θ n*min A B := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hn.2))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hn.1)
  · filter_upwards [hθ,hs] with n hn hsn
    rw [hsn,interpolatedCountMean,← neg_mul,mul_add,mul_left_comm (-v n) (1-θ n),
      mul_left_comm (-v n) (θ n)]
    let A := (-v n)*positiveCountMean (a n) (u n) (ξ n)
    let B := (-v n)*positiveCountMean (b n) (u n) (ξ n)
    change (1-θ n)*A+θ n*B ≤ max A B
    calc
      _ ≤ (1-θ n)*max A B+θ n*max A B :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hn.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hn.1)
      _ = _ := by ring

end
end Foulkes.FixedScale.Transition
