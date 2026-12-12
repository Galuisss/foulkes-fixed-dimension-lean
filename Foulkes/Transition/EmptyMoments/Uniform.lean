import Foulkes.Transition.EmptyMoments.ActualShell
import Foulkes.Transition.EmptyMoments.Real

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Filter Topology Real Spatial EmptyCenter
open LargeBox (Phases)

noncomputable section
variable {r : ℕ}

/-- The paper's scale for the insertion in the empty-count comparison. -/
def insertionOmega (q : Configuration r) (ν s : ℝ) : ℝ :=
  q.aScale*exp (ν*((q.a:ℝ)-s))*(1-exp ν^(q.b-q.a))

/-- Uniform normalized count moments on the complex saddle chart,
including the polynomial-in-logarithm cost of the actual added shells. -/
theorem eventually_moment_and_shell_le {q : CaseSequence r} (x : ℕ → Sample r)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    (hHoriz : Tendsto (fun t ↦ (q t).hScale) atTop atTop)
    {M C ε τ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hτ : 0 < τ) (hReg : Regime x M)
    (hVol : ∀ᶠ t in atTop, volume (x t).z.v ≤ C*(q t).scale)
    (hLoad : ∀ᶠ t in atTop, (q t).m ≤ (x t).w 0)
    (hHeadWidth : ∀ᶠ t in atTop, width (x t).z.v 0 ≤ C*(q t).aScale) :
    ∃ D > 0, ∃ F > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ν : Fin (r+2) → ℝ,
      (∀ i, |ν i-(x n).z.v i| ≤ EmptyComplex.slack (x n).z.v i/4) →
      ∀ ρ : ℝ, ρ ≤ min (1/8) (((q n).a:ℝ)^(-τ)) →
      ∀ p ∈ EmptyComplex.actualDisk (x n).z.v ν ρ,
      ∀ ξ : ℂ, ‖ξ‖ ≤ referenceCountGap (x n).z.v/4 →
      ∀ V : Phases r, ‖V‖ ≤ ((q n).a:ℝ)^ε → ∀ k : ℕ, ∀ s₀ ≥ (0:ℝ),
      let s := EmptyComplex.mean (q n).a (q n).b t p ξ
      let P := move p ((x n).phi false V)
      let A := ((q n).a:ℝ)^(1/2+2*ε)
      ‖iteratedDeriv k (fun w ↦ Complex.exp (center (q n) t s ξ P w)) 0‖ ≤ (k.factorial:ℝ)*D*A^k ∧
      ‖iteratedDeriv k (fun w ↦ Complex.exp (center (q n) t s ξ P w)*shell (q n) (ξ+w) P) 0‖ ≤
        (k.factorial:ℝ)*(F*log (q n).a*insertionOmega (q n) (ν 0) s₀)*A^k := by
  obtain ⟨C',hC',hM⟩ := eventually_momentWindow_of_reference x ha hn hR hH hC hε hReg hVol hLoad
  obtain ⟨B,hB,hShell⟩ := eventually_actual_shell_window q x ha hn hR hH hHoriz hC hτ hVol hLoad hHeadWidth
  let D := momentConstant r M C'
  let F := D*(3*exp 1*B)*(2*C)
  have hD : 0 < D := exp_pos _
  have hF : 0 < F := by unfold F; positivity
  refine ⟨D,hD,F,hF,?_⟩
  filter_upwards [hM,hShell,hHeadWidth] with n hm hb hhead
  intro t ht ν hν ρ hρ p hp ξ hξ V hV k s₀ hs₀
  let s := EmptyComplex.mean (q n).a (q n).b t p ξ
  have hWin : MomentWindow (q n) (x n) t s ξ p V M C' ε (referenceCountGap (x n).z.v) :=
    hm t ht ν hν ρ (hρ.trans (min_le_left _ _)) p hp ξ hξ V hV
  obtain ⟨hp₀,hsep,hSmall,hpert,hColor⟩ := hb ν hν ρ hρ p hp
  have hν' (i : Fin (r+2)) : ν i ≤ inflate (x n).z.v i := by
    have he := (le_abs_self _).trans (hν i)
    have hh := (Spatial.slack_pos (x n).z.neg i).le
    change ν i-(x n).z.v i ≤ slack (x n).z.v i/4 at he
    unfold inflate
    linarith only [he,hh]
  have hνNeg (i : Fin (r+2)) : ν i < 0 := (hν' i).trans_lt (inflate_neg (x n).z.neg i)
  have hνWidth : width (fun _ : Fin (r+2) ↦ ν 0) 0 ≤ (2*C)*(q n).aScale := by
    have hh : (1-exp (ν 0))⁻¹ ≤ width (inflate (x n).z.v) 0 := by
      unfold width
      exact inv_anti₀ (sub_pos.mpr (exp_lt_one_iff.mpr (inflate_neg (x n).z.neg 0)))
        (sub_le_sub_left (exp_le_exp.mpr (hν' 0)) 1)
    exact (hh.trans (width_inflate (x n).z.neg 0)).trans ((mul_le_mul_of_nonneg_left hhead (by norm_num)).trans_eq (by ring))
  have hsmall : exp (ξ.re+countRadius (q n).a ε)*exp (p 0).re^((q n).a+1) ≤ 1/2 := by
    exact (mul_le_mul hWin.count hSmall (by positivity) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)
  have hg := hWin.norm_shell_moment_le hp₀ hsep hsmall (one_le_exp_iff.mpr zero_le_one) hpert (hνNeg 0) hs₀ hColor k
  change _ ∧ _
  refine ⟨hWin.norm_moment_le k,hg.trans ?_⟩
  have hΩ : insertionShellScale (q n) (ν 0) s₀ ≤ (2*C)*insertionOmega (q n) (ν 0) s₀ :=
    insertionShellScale_le_rowScale (q n) (hνNeg 0) hνWidth
  suffices D*(3*exp 1*(B*log (q n).a)*insertionShellScale (q n) (ν 0) s₀) ≤
      F*log (q n).a*insertionOmega (q n) (ν 0) s₀ by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)) (by positivity)
  have hPos : 0 ≤ D*(3*exp 1*(B*log (q n).a)) := by
    have := (q n).log_a_pos
    positivity
  exact (show D*(3*exp 1*(B*log (q n).a)*insertionShellScale (q n) (ν 0) s₀) =
    (D*(3*exp 1*(B*log (q n).a)))*insertionShellScale (q n) (ν 0) s₀ by ring).trans_le
    ((mul_le_mul_of_nonneg_left hΩ hPos).trans_eq (by unfold F; ring))

end
end Foulkes.FixedScale.Transition.EmptyMoments
