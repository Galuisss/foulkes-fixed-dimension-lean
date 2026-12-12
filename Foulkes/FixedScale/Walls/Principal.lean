import Foulkes.FixedScale.Walls.Truncate

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls MeasureTheory
open scoped Classical
noncomputable section
variable {r : ℕ} {G : Subgroup (Perm (Fin (r+3)))} {A C δ : ℝ}

namespace Saddle
variable {n d : ℕ} {x : Configuration r} (z : Saddle x n d)

def averagedKernel (G : Subgroup (Perm (Fin (r+3)))) (v : Phases r) :=
  (∑ σ : G, z.analyticKernel v (z.basePoint ∘ σ.val)) / (Fintype.card G:ℂ)

def principal (B : Finset (Fin (r+3))) (G : Subgroup (Perm (Fin (r+3)))) (v : Phases r) :=
  z.averagedKernel G v * (z.weyl (retained B v) / z.leading)

def principalMass (B : Finset (Fin (r+3))) (G : Subgroup (Perm (Fin (r+3)))) :=
  (∏ i,z.sizes i) • ∫ v,z.domain.indicator (z.principal B G) v

theorem averagedKernel_continuous (h : z.Regular A) (hδ : Admissible r A δ)
    (hg : z.Cluster G δ) : Continuous (z.averagedKernel G) :=
  (continuous_finsetSum _ (fun σ _ => z.analyticKernel_continuous h hδ.toSmall
    (z.cluster_mem hδ.pos hg σ))).div_const _

theorem principal_continuous (h : z.Regular A) (hδ : Admissible r A δ)
    (hg : z.Cluster G δ) (B : Finset (Fin (r+3))) :
    Continuous (z.principal B G) := by
  unfold principal
  simp_rw [← z.weylPoly_base]
  exact (z.averagedKernel_continuous h hδ hg).mul
    (((weylPoly_continuous _).comp (retained_continuous B)).div_const _)

theorem averagedKernel_bound (h : z.Regular A) (hδ : Admissible r A δ)
    (hg : z.Cluster G δ) (v : Phases r) (hv : z.scale v ∈ z.domain) :
    ‖z.averagedKernel G (z.scale v)‖ ≤
      exp (adjustmentConstant r A) * exp (-(damping r A/2 * ‖v‖^2)) := by
  rw [averagedKernel,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have ht := sum_le_sum (s:=univ) fun σ _ =>
    z.analyticKernel_bound h hδ (z.cluster_mem hδ.pos hg σ) v hv
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card G:ℝ)] using ht

def Fixes (B : Finset (Fin (r+3))) (G : Subgroup (Perm (Fin (r+3)))) : Prop :=
  ∀ σ : G, ∀ i ∈ B, σ.val i = i

theorem principal_eq {B : Finset (Fin (r+3))} (hf : Fixes B G) (v : Phases r) :
    z.signedMean G v = z.averagedError G v (retained B v) + z.principal B G v := by
  have he (σ : G) : retained B v ∘ σ.val.symm = retained B v := by
    funext i
    by_cases hi : i ∈ B
    · simp [show σ.val.symm i = i by rw [Equiv.symm_apply_eq,hf σ i hi]]
    have hj : σ.val.symm i ∉ B := by
      intro hn
      have h := hf σ _ hn
      rw [Equiv.apply_symm_apply] at h
      exact hi (h ▸ hn)
    simp [retained,hi,hj]
  have ht (σ : G) : ((σ.val.sign:ℤ):ℂ) * z.difference v (retained B v) (z.basePoint ∘ σ.val) =
      ((σ.val.sign:ℤ):ℂ) * z.permuted σ.val v -
      z.analyticKernel v (z.basePoint ∘ σ.val) * z.weyl (retained B v) := by
    rw [difference,permuted,z.weylPoly_permute σ.val (retained B v),he]
    rcases Int.units_eq_one_or σ.val.sign with hs|hs <;> simp [hs] <;> ring
  simp only [signedMean,averagedError,alternating,ht,sum_sub_distrib,← sum_mul,principal,averagedKernel]
  rw [div_mul_div_comm,← add_div,sub_add_cancel]

theorem split_principal (h : z.Regular A) (hδ : Admissible r A δ)
    (hg : z.Cluster G δ) {B : Finset (Fin (r+3))} (hf : Fixes B G) :
    z.restrictedMass G = z.errorMass B G + z.principalMass B G := by
  have hi : Integrable (z.maskedError B G) := by
    apply IntegrableOn.integrable_indicator _ z.domain_measurable
    exact ((z.masked_continuous B h hδ hg).continuousOn.integrableOn_compact
      (show IsCompact (closedCube r) from isCompact_Icc)).mono_set fun _ hv => cube_mem.mpr hv.1
  have hj : Integrable (z.domain.indicator (z.principal B G)) := by
    apply IntegrableOn.integrable_indicator _ z.domain_measurable
    exact ((z.principal_continuous h hδ hg B).continuousOn.integrableOn_compact
      (show IsCompact (closedCube r) from isCompact_Icc)).mono_set fun _ hv => cube_mem.mpr hv.1
  have he : z.restricted G = z.maskedError B G + z.domain.indicator (z.principal B G) := by
    funext v
    by_cases hv : v ∈ z.domain <;> simp [restricted,maskedError,hv,z.principal_eq hf]
  simp only [restrictedMass,he,Pi.add_apply,integral_add hi hj,smul_add,errorMass,principalMass]

end Saddle

variable {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
    {B : Finset (Fin (r+3))}

/-- Uniformly through the row walls, the leading integral only needs the
phases of bounded letters in the Weyl polynomial. -/
theorem principal_reduction (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t)
    (hr : RowLimits s) (hb : GrowsOutside B Z) (hf : Saddle.Fixes B (rowGroup s)) :
    Tendsto (fun t => (Z t).fullMass-(Z t).principalMass B (rowGroup s)) atTop (𝓝 0) := by
  obtain ⟨δ,⟨hδ,hg⟩,hc⟩ := ((hr.cluster h).and
    (Saddle.outerCondition_small r h.exists.choose_spec.one)).exists
  have hl := (truncation_vanish h ha hC hd hδ hc hg).add (hb.error_vanish h hδ hg)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [h,hg] with t ht he
  rw [(Z t).split_principal ht hδ he hf]; abel

end
end Foulkes.FixedScale.LargeBox
