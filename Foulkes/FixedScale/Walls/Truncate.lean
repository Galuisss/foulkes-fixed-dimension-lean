import Foulkes.FixedScale.Walls.OuterWeyl

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls MeasureTheory
open scoped Classical
noncomputable section
variable {r : ℕ} {G : Subgroup (Perm (Fin (r+3)))} {A C δ : ℝ}

namespace Saddle
variable {n d : ℕ} {x : Configuration r} (z : Saddle x n d)

def outerCondition (r : ℕ) (A δ : ℝ) :=
  2*δ*deformConstant r A*momentBound r ≤ 4*damping r A

theorem outerCondition_small (r : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), outerCondition r A δ := by
  have ht : Tendsto (fun t => 2*t*deformConstant r A*momentBound r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t => 2*t*deformConstant r A*momentBound r) := by fun_prop
    simpa using hc.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0) |>.tendsto
  exact ht.eventually (ge_mem_nhds (mul_pos (by norm_num) (damping_pos hA)))

def restricted (G : Subgroup (Perm (Fin (r+3)))) := z.domain.indicator (z.signedMean G)

theorem continuous_signedMean (G : Subgroup (Perm (Fin (r+3)))) :
    Continuous (z.signedMean G) :=
  (continuous_finsetSum _ (fun σ _ =>
    continuous_const.mul (z.continuous_permuted σ.val))).div_const _

theorem truncation_bound (h : z.Regular A) (ha : r+3 ≤ x.a) (hd : (d:ℝ) ≤ C*n)
    (hδ : Admissible r A δ) (hc : outerCondition r A δ) (hg : z.Cluster G δ)
    (v : Phases r) (hv : v ∈ closedCube r) :
    ‖z.signedMean G v-z.restricted G v‖ ≤
      (exterior A C * (n:ℝ)^3)^(pairs (r+3)).card * exp (-damping r A*n) := by
  have he := exterior_pos (C:=C) h.one
  by_cases ho : v ∈ z.domain
  · rw [restricted,Set.indicator_of_mem ho,sub_self,norm_zero]; positivity
  rw [restricted,Set.indicator_of_notMem ho,sub_zero,signedMean,norm_div,norm_mul,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (z.leading_pos h),
    div_le_iff₀ (by have := z.leading_pos h; positivity)]
  let M := (exterior A C * (n:ℝ)^3)^(pairs (r+3)).card * exp (-damping r A*n)
  have hb (σ : G) : ‖((σ.val.sign:ℤ):ℂ)*z.permuted σ.val v‖ ≤ M*z.leading := by
    have hu : ‖((σ.val.sign:ℤ):ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or σ.val.sign with hh|hh <;> simp [hh]
    rw [norm_mul,hu,one_mul,permuted,norm_mul]
    refine (mul_le_mul (z.permuted_decay h hδ.toSmall hc (z.cluster_mem hδ.pos hg σ) hv ho)
      (z.exterior_permuted h ha hd _ _) (norm_nonneg _) (exp_pos _).le).trans_eq ?_
    unfold M; ring
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun σ _ => hb σ)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold M; ring

def restrictedMass (G : Subgroup (Perm (Fin (r+3)))) :=
  (∏ i, z.sizes i) • ∫ v,z.restricted G v

def outerConstant (r : ℕ) (A C : ℝ) :=
  (1+C)^(r+3) * (exterior A C)^(pairs (r+3)).card * (volume.real (closedCube r))

def outerDegree (r : ℕ) := 2*(r+3)+3*(pairs (r+3)).card

theorem truncation_estimate (h : z.Regular A) (ha : r+3 ≤ x.a) (hC : 1 ≤ C) (hd : (d:ℝ) ≤ C*n)
    (hδ : Admissible r A δ) (hc : outerCondition r A δ) (hg : z.Cluster G δ) :
    ‖z.fullMass-z.restrictedMass G‖ ≤
      outerConstant r A C * ((n:ℝ)^outerDegree r * exp (-damping r A*n)) := by
  have hi : IntegrableOn (z.signedMean G) (closedCube r) :=
    (z.continuous_signedMean G).continuousOn.integrableOn_compact isCompact_Icc
  have hp : IntegrableOn (z.restricted G) (closedCube r) := hi.indicator z.domain_measurable
  have hs : ∏ i,z.sizes i ≤ ((1+C)*(n:ℝ)^2)^(r+3) := by
    have ht := prod_le_prod₀ (s:=univ) (fun i _ => (z.sizes_pos i).le)
      (fun i _ => z.size_upper hC hd i)
    simpa only [prod_const,card_univ,Fintype.card_fin] using ht
  have he : (closedCube r).indicator (z.restricted G) = z.restricted G := by
    funext v
    by_cases hv : v ∈ closedCube r
    · rw [Set.indicator_of_mem hv]
    have ht : v ∉ z.domain := fun h => hv (cube_mem.mpr h.1)
    rw [Set.indicator_of_notMem hv,restricted,Set.indicator_of_notMem ht]
  have hI : ∫ v,z.restricted G v = ∫ v in closedCube r,z.restricted G v := by
    rw [← integral_indicator (show MeasurableSet (closedCube r) from measurableSet_Icc),he]
  rw [← z.mean_mass h G,restrictedMass,hI,← smul_sub,← integral_sub hi hp,norm_smul,
    Real.norm_eq_abs,abs_of_pos z.sizes_prod_pos]
  have hf : volume (closedCube r) < ⊤ := isCompact_Icc.measure_lt_top
  have hbound := norm_setIntegral_le_of_norm_le_const hf (f:=fun v => z.signedMean G v-z.restricted G v)
    (z.truncation_bound h ha hd hδ hc hg)
  refine (mul_le_mul hs hbound (norm_nonneg _) (by have := zero_lt_one.trans_le hC; positivity)).trans_eq ?_
  rw [outerDegree,outerConstant,pow_add (n:ℝ),mul_pow (1+C) ((n:ℝ)^2),
    mul_pow (exterior A C) ((n:ℝ)^3),pow_mul (n:ℝ) 2,pow_mul (n:ℝ) 3]
  ac_rfl

end Saddle

variable {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}

theorem truncation_vanish (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t)
    (hδ : Saddle.Admissible r A δ) (hc : Saddle.outerCondition r A δ)
    (hg : ∀ᶠ t in atTop, (Z t).Cluster G δ) :
    Tendsto (fun t => (Z t).fullMass-(Z t).restrictedMass G) atTop (𝓝 0) := by
  have hN := tendsto_atTop_mono (fun t => (Z t).hn) ha
  have hp := Saddle.damping_pos (r:=r) h.exists.choose_spec.one
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (Saddle.outerDegree r) (Saddle.damping r A) hp).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN)
  have hl := ht.const_mul (Saddle.outerConstant r A C)
  simp only [Function.comp_def,rpow_natCast,mul_zero] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [h,ha.eventually (eventually_ge_atTop (r+3)),hd,hg] with t ht hb hD he
  exact (Z t).truncation_estimate ht hb hC hD hδ hc he

end
end Foulkes.FixedScale.LargeBox
