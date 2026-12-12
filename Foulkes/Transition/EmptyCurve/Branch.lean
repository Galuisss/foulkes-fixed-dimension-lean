import Foulkes.Transition.EmptyCurve.Coercivity
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Real Set Filter ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

structure Admissible {r : ℕ} (x : Configuration r) (J : ℝ) (z : Coordinates r) : Prop where
  neg : ∀ k, z.1 k < 0
  count : z.2.1 ∈ Ioo (0:ℝ) J
  logA : ∀ i : PositiveAlphabet r x.a, z.2.2+positiveSpatialLog i z.1 < 0
  logB : ∀ i : PositiveAlphabet r x.b, z.2.2+positiveSpatialLog i z.1 < 0

def point {r : ℕ} {x : Configuration r} {t J : ℝ} {W : Fin (r+2) → ℝ}
    (z : EmptyCountStationary x t J W) : Coordinates r :=
  (z.w,z.s,z.xi)

theorem admissible_point {r : ℕ} {x : Configuration r} {t J : ℝ} (ht : t ∈ Icc 0 1)
    (hJ : J ≤ x.a) {W : Fin (r+2) → ℝ} (z : EmptyCountStationary x t J W) :
    Admissible x J (point z) :=
  ⟨z.neg,z.count_mem,fun i => add_neg_of_nonpos_of_neg (z.xi_nonpos ht hJ) (positiveSpatialLog_neg z.w z.neg i),
    fun i => add_neg_of_nonpos_of_neg (z.xi_nonpos ht hJ) (positiveSpatialLog_neg z.w z.neg i)⟩

theorem residual_point {r : ℕ} {x : Configuration r} {t J : ℝ} {W : Fin (r+2) → ℝ}
    (z : EmptyCountStationary x t J W) : residual x W t (point z) = 0 := by
  refine Prod.ext (funext fun i => sub_eq_zero.mpr (z.loads i)) (Prod.ext (sub_self _) ?_)
  exact sub_eq_zero.mpr z.count_eq.symm

private theorem blend_lt {t a b c : ℝ} (ht : t ∈ Icc 0 1) (ha : a < c) (hb : b < c) :
    (1-t)*a+t*b < c := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (le_max_right a b) ht.1)
  exact (show (1-t)*a+t*b ≤ max a b by linarith only [h]).trans_lt (max_lt ha hb)

private theorem admissible_segment {r : ℕ} {x : Configuration r} {J : ℝ} {a b : Coordinates r}
    (ha : Admissible x J a) (hb : Admissible x J b) {u : ℝ} (hu : u ∈ Icc 0 1) :
    Admissible x J ((1-u) • a+u • b) := by
  refine ⟨fun k => blend_lt hu (ha.neg k) (hb.neg k),⟨?_,blend_lt hu ha.count.2 hb.count.2⟩,?_,?_⟩
  · change 0 < (1-u)*a.2.1+u*b.2.1
    linarith only [blend_lt hu (neg_lt_zero.mpr ha.count.1) (neg_lt_zero.mpr hb.count.1)]
  all_goals
    intro i
    change (1-u)*a.2.2+u*b.2.2+positiveSpatialLog i ((1-u) • a.1+u • b.1) < 0
    rw [map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    rw [show (1-u)*a.2.2+u*b.2.2+((1-u)*positiveSpatialLog i a.1+u*positiveSpatialLog i b.1) =
      (1-u)*(a.2.2+positiveSpatialLog i a.1)+u*(b.2.2+positiveSpatialLog i b.1) by ring]
    first | exact blend_lt hu (ha.logA i) (hb.logA i) | exact blend_lt hu (ha.logB i) (hb.logB i)

/-- For fixed mixing, the exact stationary residual is injective throughout the
admissible count interval. -/
theorem residual_injective {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ)
    {t J : ℝ} (ht : t ∈ Icc 0 1) (hJ : J ≤ x.a) :
    Set.InjOn (residual x W t) {z | Admissible x J z} := by
  intro a ha b hb heq
  by_contra! hab
  let e := b-a
  have he : e ≠ 0 := sub_ne_zero.mpr hab.symm
  let line (u : ℝ) := (1-u) • a+u • b
  let f (u : ℝ) := pair e (residual x W t (line u))
  have h (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivAt f (quadratic x t (line u) e) u ∧ 0 < quadratic x t (line u) e := by
    have hl : HasDerivAt line e u := by
      simpa only [e, line, id, one_smul, neg_smul, neg_add_eq_sub] using
        (((hasDerivAt_id u).const_sub 1).smul_const a).fun_add ((hasDerivAt_id u).smul_const b)
    have hz := admissible_segment ha hb hu
    have hsa := hz.count.2.le.trans hJ
    have hsb : (line u).2.1 ≤ x.b := hsa.trans (by exact_mod_cast x.a_le_b)
    exact ⟨hasDerivAt_pair_residual x W t hl (hz.neg 0) (by linarith only [hsa])
      (by linarith only [hsb]) hz.logA hz.logB, quadratic_pos x ht (hz.neg 0) hsa hz.logA hz.logB he⟩
  have hmono : StrictMonoOn f (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro u hu
      exact (h u hu).1.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨hd,hp⟩ := h u (interior_subset hu)
      rw [hd.deriv]
      exact hp
  have hlt := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [f, line, heq] at hlt

private theorem eventually_admissible {r : ℕ} {x : Configuration r} {J t : ℝ}
    {f : ℝ → Coordinates r} (hf : ContinuousAt f t) (h : Admissible x J (f t)) :
    ∀ᶠ u in 𝓝 t, Admissible x J (f u) := by
  have hneg : ∀ᶠ u in 𝓝 t, ∀ k, (f u).1 k < 0 :=
    eventually_all.mpr fun k => ((continuous_apply k).continuousAt.comp hf.fst).eventually_lt_const (h.neg k)
  have hcount := hf.snd.fst.eventually_mem (Ioo_mem_nhds h.count.1 h.count.2)
  have hlog {d : ℕ} (hl : ∀ i : PositiveAlphabet r d, (f t).2.2+positiveSpatialLog i (f t).1 < 0) :
      ∀ᶠ u in 𝓝 t, ∀ i : PositiveAlphabet r d, (f u).2.2+positiveSpatialLog i (f u).1 < 0 :=
    eventually_all.mpr fun i =>
      (hf.snd.snd.add ((positiveSpatialLog i).continuous.continuousAt.comp hf.fst)).eventually_lt_const (hl i)
  filter_upwards [hneg,hcount,hlog h.logA,hlog h.logB] with u hn hc hp hq
  exact ⟨hn,hc,hp,hq⟩

/-- Local analytic solutions extend in the real mixing parameter at both endpoints. -/
theorem exists_analytic_branch {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ)
    {t J : ℝ} (ht : t ∈ Icc 0 1) (hJ : J ≤ x.a) {z : Coordinates r}
    (hz : Admissible x J z) (hr : residual x W t z = 0) :
    ∃ f : ℝ → Coordinates r, AnalyticAt ℝ f t ∧ f t = z ∧
      ∀ᶠ u in 𝓝 t, Admissible x J (f u) ∧ residual x W u (f u) = 0 := by
  let F (p : ℝ × Coordinates r) := residual x W p.1 p.2
  let D := fderiv ℝ F (t,z) ∘L ContinuousLinearMap.inr ℝ ℝ (Coordinates r)
  have hsa := hz.count.2.le.trans hJ
  have hsb : z.2.1 ≤ x.b := hsa.trans (by exact_mod_cast x.a_le_b)
  have ha : z.2.1 < (x.a:ℝ)+1 := by linarith only [hsa]
  have hb : z.2.1 < (x.b:ℝ)+1 := by linarith only [hsb]
  have hF : AnalyticAt ℝ F (t,z) := analyticAt_residual x W (hz.neg 0) ha hb hz.logA hz.logB
  have hfix : HasFDerivAt (residual x W t) D z := by
    have hIn : HasFDerivAt (fun p : Coordinates r => (t,p)) (ContinuousLinearMap.inr ℝ ℝ _) z := by
      simpa using (ContinuousLinearMap.inr ℝ ℝ _).hasFDerivAt (x:=z) |>.const_add (t,0)
    exact hF.differentiableAt.hasFDerivAt.comp z hIn
  have hzero (e : Coordinates r) (he : e ≠ 0) : D e ≠ 0 := by
    intro hDe
    let line (u : ℝ) := z+u • e
    have hl : HasDerivAt line e (0:ℝ) := by
      simpa only [id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z
    have hbase : line 0 = z := by simp [line]
    have hc := (hbase.symm ▸ hfix).comp_hasDerivAt 0 hl
    have hd := (pair e).hasFDerivAt.comp_hasDerivAt 0 hc
    have hq := hasDerivAt_pair_residual x W t hl
      (by simpa only [hbase] using hz.neg 0) (by simpa only [hbase] using ha)
      (by simpa only [hbase] using hb) (by simpa only [hbase] using hz.logA)
      (by simpa only [hbase] using hz.logB)
    have heq := hq.unique hd
    change quadratic x t (line 0) e = pair e (D e) at heq
    rw [hbase,hDe,map_zero] at heq
    exact (quadratic_pos x ht (hz.neg 0) hsa hz.logA hz.logB he).ne' heq
  have hInj : Function.Injective D := by
    intro a b hab
    by_contra! hn
    exact hzero (a-b) (sub_ne_zero.mpr hn) (by simp only [map_sub,hab,sub_self])
  have hSurj : Function.Surjective D := LinearMap.injective_iff_surjective.mp hInj
  have hInv : D.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hSurj), rfl⟩
  let H := hF.contDiffAt (n:=ω)
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let f := H.implicitFunction hω hInv
  have hf : AnalyticAt ℝ f t := (H.contDiffAt_implicitFunction hω hInv).analyticAt
  have hf₀ : f t = z := H.implicitFunction_apply_self hω hInv
  refine ⟨f,hf,hf₀,?_⟩
  have hop : Admissible x J (f t) := hf₀.symm ▸ hz
  have hroot := H.eventually_apply_implicitFunction hω hInv
  filter_upwards [eventually_admissible hf.continuousAt hop,hroot] with u hu hv
  exact ⟨hu,hv.trans hr⟩

end
end Foulkes.FixedScale.Transition.EmptyCurve
