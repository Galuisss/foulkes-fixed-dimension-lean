import Foulkes.Transition.EmptyCurve.Branch
import Foulkes.Transition.EmptyEndpoints.Sequence
import Foulkes.Transition.EmptySign.Basic
import Foulkes.Transition.StationaryCurveExponent

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Real Set Filter ContinuousLinearMap
open scoped Topology
noncomputable section

/-- An arbitrary selection of strict real mixed saddles agrees with a single
real-parameter curve analytic at every point of the closed mixing interval. -/
theorem exists_analytic_selection {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ)
    {J : ℝ} (hJ : J ≤ x.a) (z : ∀ t, t ∈ Icc (0:ℝ) 1 → EmptyCountStationary x t J W) :
    ∃ F : ℝ → Coordinates r, (∀ t ht, F t = point (z t ht)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ F t) := by
  have hbranch (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    exists_analytic_branch x W ht hJ (admissible_point ht hJ (z t ht)) (residual_point (z t ht))
  obtain ⟨f₀,hf₀,_,hr₀⟩ := hbranch 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨f₁,hf₁,_,hr₁⟩ := hbranch 1 (right_mem_Icc.mpr zero_le_one)
  let F (t : ℝ) := if ht : t ∈ Icc (0:ℝ) 1 then point (z t ht) else if t < 0 then f₀ t else f₁ t
  have hpoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : F t = point (z t ht) := dite_eq_left ht
  have hagree {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {p : Coordinates r}
      (ha : Admissible x J p) (hr : residual x W u p = 0) : F u = p := by
    rw [hpoint u hu]
    exact residual_injective x W hu hJ (admissible_point hu hJ (z u hu)) ha
      ((residual_point (z u hu)).trans hr.symm)
  refine ⟨F,hpoint,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with h₀ | h₀
  · subst t
    apply hf₀.congr
    filter_upwards [hr₀,Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with u hu hlt
    by_cases h : u < 0
    · have hn : u ∉ Icc (0:ℝ) 1 := fun hu => (not_lt_of_ge hu.1) h
      simp only [F,dite_eq_right hn,ite_eq_left h]
    · exact (hagree ⟨le_of_not_gt h,hlt.le⟩ hu.1 hu.2).symm
  rcases ht.2.eq_or_lt with h₁ | h₁
  · subst t
    apply hf₁.congr
    filter_upwards [hr₁,Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with u hu hgt
    by_cases h : u ≤ 1
    · exact (hagree ⟨hgt.le,h⟩ hu.1 hu.2).symm
    · have hn : u ∉ Icc (0:ℝ) 1 := fun hu => h hu.2
      simp only [F,dite_eq_right hn,ite_eq_right (not_lt_of_ge (le_of_lt (mem_Ioi.mp hgt)))]
  obtain ⟨f,hf,_,hr⟩ := hbranch t ht
  apply hf.congr
  filter_upwards [hr,Ioo_mem_nhds h₀ h₁] with u hu huv
  exact (hagree (Ioo_subset_Icc_self huv) hu.1 hu.2).symm

/-- The derivative of the action at a stationary pair is the negative
real insertion, including for derivatives at the endpoints. -/
theorem hasDerivAt_action {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ)
    {t J : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hJ : J ≤ x.a)
    {w : ℝ → Fin (r+2) → ℝ} {s : ℝ → ℝ}
    (hw : DifferentiableAt ℝ w t) (hs : DifferentiableAt ℝ s t)
    (z : EmptyCountStationary x t J W) (hw₀ : w t = z.w) (hs₀ : s t = z.s) :
    HasDerivAt (fun u => EmptyEndpoints.action x W (w u) (s u) u)
      (-(EmptySign.insertion x.a x.b (w t) (s t)
        (interpolatedCountTilt x.a x.b (w t 0) t (s t)))) t := by
  let v (u : ℝ) := w u 0
  let ξ (u : ℝ) := interpolatedCountTilt x.a x.b (v u) u (s u)
  let projection := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) 0
  have hV : DifferentiableAt ℝ v t := projection.differentiableAt.comp t hw
  have hv : v t < 0 := by simpa only [v,hw₀] using z.neg 0
  have hsa₀ : s t ≤ x.a := hs₀ ▸ z.count_mem.2.le.trans hJ
  have hsb₀ : s t ≤ x.b := hsa₀.trans (by exact_mod_cast x.a_le_b)
  have hsa : s t < (x.a:ℝ)+1 := by linarith only [hsa₀]
  have hsb : s t < (x.b:ℝ)+1 := by linarith only [hsb₀]
  have hA := (hasFDerivAt_axisCountDeriv hV.hasFDerivAt hs.hasFDerivAt hv x.a x.b hsb).differentiableAt
  have hB := (hasFDerivAt_axisCountDeriv hV.hasFDerivAt hs.hasFDerivAt hv x.b x.a hsa).differentiableAt
  have hξ : DifferentiableAt ℝ ξ t :=
    (((differentiableAt_id : DifferentiableAt ℝ (fun u : ℝ => u) t).const_sub 1).mul hA).add
      ((differentiableAt_id : DifferentiableAt ℝ (fun u : ℝ => u) t).mul hB)
  have hξ₀ : ξ t = z.xi := by simp only [ξ,v,hw₀,hs₀,EmptyCountStationary.xi]
  have had := admissible_point ht hJ z
  have hp : ∀ i : PositiveAlphabet r x.a, ξ t+positiveSpatialLog i (w t) < 0 := by
    simpa only [hξ₀,hw₀,point] using had.logA
  have hq : ∀ i : PositiveAlphabet r x.b, ξ t+positiveSpatialLog i (w t) < 0 := by
    simpa only [hξ₀,hw₀,point] using had.logB
  have hcount : interpolatedCountMean x.a x.b (fun k => exp (w t k)) t (ξ t) = s t := by
    rw [hξ₀,hw₀,hs₀]
    exact z.count_eq.symm
  have hload (k : Fin (r+2)) : mixedSpatialLoad x t (s t) (ξ t) (w t) k = W k := by
    rw [hξ₀,hw₀,hs₀]
    exact z.loads k
  have hd := mixedStationaryExponent_hasDerivAt x W hs.hasDerivAt hξ.hasDerivAt hw.hasDerivAt
    hv hsa hsb hp hq hcount rfl (fun k => Or.inr (hload k))
  simp only [EmptyEndpoints.action, EmptySign.insertion]
  exact hd.congr_deriv (by dsimp only [ξ,v]; ring)

/-- Extend a selection of exact strict mixed-count saddles to the full real
line, with the stationary action derivative on the closed mixing interval. -/
theorem exists_action_curve {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ)
    {J : ℝ} (hJ : J ≤ x.a) (z : ∀ t, t ∈ Icc (0:ℝ) 1 → EmptyCountStationary x t J W) :
    ∃ (w : ℝ → Fin (r+2) → ℝ) (s : ℝ → ℝ),
      (∀ t ht, w t = (z t ht).w ∧ s t = (z t ht).s) ∧
      (∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ w t ∧ AnalyticAt ℝ s t) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        HasDerivAt (fun u => EmptyEndpoints.action x W (w u) (s u) u)
          (-(EmptySign.insertion x.a x.b (w t) (s t)
            (interpolatedCountTilt x.a x.b (w t 0) t (s t)))) t := by
  obtain ⟨F,hF,hAnalytic⟩ := exists_analytic_selection x W hJ z
  let w (t : ℝ) := (F t).1
  let s (t : ℝ) := (F t).2.1
  have hpoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w t = (z t ht).w ∧ s t = (z t ht).s := by
    change (F t).1 = (z t ht).w ∧ (F t).2.1 = (z t ht).s
    rw [hF t ht]
    exact ⟨rfl,rfl⟩
  have hanalytic (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : AnalyticAt ℝ w t ∧ AnalyticAt ℝ s t :=
    ⟨analyticAt_fst.comp (hAnalytic t ht),analyticAt_fst.comp (analyticAt_snd.comp (hAnalytic t ht))⟩
  refine ⟨w,s,hpoint,hanalytic,?_⟩
  intro t ht
  exact hasDerivAt_action x W ht hJ (hanalytic t ht).1.differentiableAt
    (hanalytic t ht).2.differentiableAt (z t ht) (hpoint t ht).1 (hpoint t ht).2

end
end Foulkes.FixedScale.Transition.EmptyCurve
