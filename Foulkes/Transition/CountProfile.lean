import Foulkes.Transition.CountElimination
import Foulkes.Transition.MixedLoadPerturbation
import Foulkes.Transition.EmptyCountPole
import Mathlib.Analysis.Calculus.DerivativeTest

namespace Foulkes.FixedScale.Transition

open Finset Real Filter Set Topology Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

theorem positiveSpatialLog_neg {r d : ℕ} (w : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) (i : PositiveAlphabet r d) : positiveSpatialLog i w < 0 := by
  simp only [positiveSpatialLog_apply]
  obtain ⟨j,hj⟩ := i.property
  exact sum_neg' (fun l _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hw l).le)
    ⟨j.succ,mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast hj) (hw _)⟩

private theorem positiveCountMean_pos {r d : ℕ} (hd : 1 ≤ d) (w : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) (ξ : ℝ) (hξ : ξ ≤ 0) :
    0 < positiveCountMean d (fun k => exp (w k)) ξ := by
  let f (i : Fin (r+2)) : ℕ := if i=Fin.succ 0 then 1 else 0
  have hf : ∑ i, f i = 1 := by
    unfold f
    rw [sum_ite_eq']
    exact ite_eq_left (Finset.mem_univ (Fin.succ (0:Fin (r+1))))
  let β : PositiveAlphabet r d := ⟨⟨⟨1,Nat.lt_succ_of_le hd⟩,⟨f,mem_piAntidiag.mpr
    ⟨hf,by simp⟩⟩⟩,⟨0,by change 0 < f ((0:Fin (r+1)).succ); simp [f]⟩⟩
  let q := fun i : PositiveAlphabet r d => exp ξ*positiveWeight (fun k => exp (w k)) i
  have hp (i : PositiveAlphabet r d) : 0 < q i := mul_pos (exp_pos _) (prod_pos fun _ _ => by positivity)
  have hh (i : PositiveAlphabet r d) : q i < 1 := by
    unfold q
    rw [← exp_positiveSpatialLog,← exp_add]
    exact exp_lt_one_iff.mpr (add_neg_of_nonpos_of_neg hξ (positiveSpatialLog_neg w hw i))
  unfold positiveCountMean
  exact (div_pos (hp β) (sub_pos.mpr (hh β))).trans_le (single_le_sum (s:=univ)
    (f:=fun i => q i/(1-q i)) (fun i _ => div_nonneg (hp i).le (sub_nonneg.mpr (hh i).le)) (mem_univ β))

theorem interpolatedCountTilt_nonpos {a b : ℕ} {v t s : ℝ}
    (hv : v < 0) (ht : t ∈ Set.Icc 0 1) (hsa : s < (a:ℝ)+1) (hsb : s < (b:ℝ)+1) :
    interpolatedCountTilt a b v t s ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (axisCountDeriv_nonpos hv a b hsb))
    (mul_nonpos_of_nonneg_of_nonpos ht.1 (axisCountDeriv_nonpos hv b a hsa))

private theorem countCenterResidual_strictMono {r a b : ℕ} (hab : a ≤ b) (w : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    StrictMonoOn (fun s => countCenterResidual a b t (w,s)) (Set.Iio ((a:ℝ)+1)) := by
  have hD (s : ℝ) (hs : s < (a:ℝ)+1) :
      ∃ q : ℝ, 0 < q ∧ HasDerivAt (fun z => countCenterResidual a b t (w,z)) q s := by
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    have hs' : s < (b:ℝ)+1 := by linarith only [hs,hab']
    let ξ := interpolatedCountTilt a b (w 0) t s
    have hξ : ξ ≤ 0 := interpolatedCountTilt_nonpos (hw 0) ht hs hs'
    have hconv {d : ℕ} (i : PositiveAlphabet r d) :
        exp ξ*positiveWeight (fun k => exp (w k)) i < 1 := by
      rw [← exp_positiveSpatialLog,← exp_add]
      exact exp_lt_one_iff.mpr (add_neg_of_nonpos_of_neg hξ (positiveSpatialLog_neg w hw i))
    have h := hasDerivAt_countResidual (fun k => exp (w k)) (w 0) t s (hw 0) ht.1 ht.2
      (fun _ => (exp_pos _).le) hs hs' hconv hconv
    exact ⟨_,zero_lt_one.trans_le h.1,h.2⟩
  apply strictMonoOn_of_deriv_pos (convex_Iio _)
  · intro s hs
    obtain ⟨_,_,h⟩ := hD s hs
    exact h.continuousAt.continuousWithinAt
  · intro s hs
    obtain ⟨_,hh,h⟩ := hD s (Set.mem_Iio.mp (interior_subset hs))
    rw [h.deriv]
    exact hh

/-- The uniquely selected interior real count, wherever the count
constraint admits such a center. -/
def countProfileCenter {r : ℕ} (a b : ℕ) (t J : ℝ) (w : Fin (r+2) → ℝ) : ℝ :=
  if h : ∃! s, s ∈ Set.Ioo (0:ℝ) J ∧ countCenterResidual a b t (w,s) = 0 then
    Classical.choose h.exists else 0

theorem countProfileCenter_spec {r a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) {t J : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hJa : J < (a:ℝ)+1)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0)
    (hmean : interpolatedCountMean a b (fun k => exp (w k)) t 0 < J) :
    countProfileCenter a b t J w ∈ Set.Ioo (0:ℝ) J ∧
      countCenterResidual a b t (w,countProfileCenter a b t J w) = 0 := by
  have hconv {d : ℕ} (i : PositiveAlphabet r d) : positiveWeight (fun k => exp (w k)) i < 1 := by
    rw [← exp_positiveSpatialLog]
    exact exp_lt_one_iff.mpr (positiveSpatialLog_neg w hw i)
  obtain ⟨s,hs,huniq⟩ := existsUnique_stationary_count hab (hw 0) ht hJ hJa (fun k => exp (w k))
    (fun _ => (exp_pos _).le) hconv hconv hmean.le
  have hsa := hs.1.2.trans_lt hJa
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hsb : s < (b:ℝ)+1 := by linarith only [hsa,hab']
  let ξ := interpolatedCountTilt a b (w 0) t s
  have hξ : ξ ≤ 0 := interpolatedCountTilt_nonpos (hw 0) ht hsa hsb
  have hsmall {d : ℕ} : positiveCountMean d (fun k => exp (w k)) ξ ≤
      positiveCountMean d (fun k => exp (w k)) 0 :=
    sub_nonneg.mp (positiveCountMean_sub_tilt_le w hξ (positiveSpatialLog_neg w hw)).1
  have hs' : s < J := by
    rw [hs.2]
    refine lt_of_le_of_lt ?_ hmean
    exact add_le_add (mul_le_mul_of_nonneg_left (hsmall (d:=a)) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hsmall (d:=b)) ht.1)
  have hpA := positiveCountMean_pos ha w hw ξ hξ
  have hpB := positiveCountMean_pos (ha.trans hab) w hw ξ hξ
  have hpos : 0 < s := by
    let A := positiveCountMean a (fun k => exp (w k)) ξ
    let B := positiveCountMean b (fun k => exp (w k)) ξ
    have h := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left A B) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (min_le_right A B) ht.1)
    have h' : (1-t)*min A B + t*min A B ≤ s := h.trans_eq hs.2.symm
    exact (lt_min hpA hpB).trans_le ((le_of_eq (by ring : min A B = (1-t)*min A B+t*min A B)).trans h')
  have h : ∃! z, z ∈ Set.Ioo (0:ℝ) J ∧ countCenterResidual a b t (w,z) = 0 := by
    refine ⟨s,⟨⟨hpos,hs'⟩,sub_eq_zero.mpr hs.2⟩,fun z hz => ?_⟩
    exact huniq z ⟨⟨hz.1.1.le,hz.1.2.le⟩,sub_eq_zero.mp hz.2⟩
  simpa only [countProfileCenter,dite_eq_left h] using Classical.choose_spec h.exists

/-- The genuinely selected count center is analytic throughout the
strict feasible spatial region, so it can be eliminated in the real
spatial minimization. -/
theorem analytic_countProfileCenter_spec {r a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) {t J : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hJa : J < (a:ℝ)+1)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0)
    (hmean : interpolatedCountMean a b (fun k => exp (w k)) t 0 < J) :
    AnalyticAt ℝ (countProfileCenter a b t J) w ∧
      (∀ᶠ u in 𝓝 w, countCenterResidual a b t (u,countProfileCenter a b t J u) = 0) := by
  let s := countProfileCenter a b t J w
  have hs := countProfileCenter_spec hab ha ht hJ hJa w hw hmean
  have hsa := hs.1.2.trans hJa
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hsb : s < (b:ℝ)+1 := by linarith only [hsa,hab']
  have hξ := interpolatedCountTilt_nonpos (hw 0) ht hsa hsb
  have h {d : ℕ} (i : PositiveAlphabet r d) :
      interpolatedCountTilt a b (w 0) t s+positiveSpatialLog i w < 0 :=
    add_neg_of_nonpos_of_neg hξ (positiveSpatialLog_neg w hw i)
  obtain ⟨f,hf,hf₀,hroot⟩ := exists_analytic_countCenter t w s (hw 0) hsa hsb ht.1 ht.2 h h hs.2
  have hneg : ∀ᶠ u : Fin (r+2) → ℝ in 𝓝 w, ∀ i, u i < 0 :=
    Filter.eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_lt_const (hw i)
  have hfI : ∀ᶠ u in 𝓝 w, f u ∈ Set.Ioo (0:ℝ) J := by
    apply hf.continuousAt.eventually_mem
    rw [hf₀]
    exact Ioo_mem_nhds hs.1.1 hs.1.2
  have heq : countProfileCenter a b t J =ᶠ[𝓝 w] f := by
    filter_upwards [hroot,hneg,hfI] with u hu1 hu2 hu3
    have he : ∃! s, s ∈ Set.Ioo (0:ℝ) J ∧ countCenterResidual a b t (u,s) = 0 := by
      refine ⟨f u,⟨hu3,hu1⟩,fun z hz => ?_⟩
      exact (countCenterResidual_strictMono hab u hu2 ht).injOn
        (hz.1.2.trans hJa) (hu3.2.trans hJa) (hz.2.trans hu1.symm)
    rw [countProfileCenter,dite_eq_left he]
    exact he.unique (Classical.choose_spec he.exists) ⟨hu3,hu1⟩
  refine ⟨hf.congr heq.symm, ?_⟩
  filter_upwards [heq,hroot] with u hu hv
  rw [hu,hv]

theorem analyticAt_countProfileCenter {r a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) {t J : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hJa : J < (a:ℝ)+1)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0)
    (hmean : interpolatedCountMean a b (fun k => exp (w k)) t 0 < J) :
    AnalyticAt ℝ (countProfileCenter a b t J) w :=
  (analytic_countProfileCenter_spec hab ha ht hJ hJa w hw hmean).1

end
end Foulkes.FixedScale.Transition
