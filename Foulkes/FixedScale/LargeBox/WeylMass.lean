import Foulkes.FixedScale.LargeBox.WeylOutside

namespace Foulkes.FixedScale.LargeBox
open Finset Real MeasureTheory Filter Topology
noncomputable section

namespace Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A C : ℝ}

def fullMass := (∏ i, z.sizes i) • ∫ v in closedCube r, z.relative v

def outerLimit (r : ℕ) (C : ℝ) :=
  (1+C)^(r+3) * (1+π*(1+C))^((r+3)*(r+3)) * (volume.real (closedCube r))

def outerPower (r : ℕ) := 2*(r+3)+2*((r+3)*(r+3))

theorem full_bound (h : z.Regular A) (hv : z.narrow) (hC : 1 ≤ C) (hd : (d:ℝ) ≤ C*n) :
    ‖z.fullMass-z.centralMass‖ ≤ outerLimit r C * ((n:ℝ)^outerPower r * exp (-damping r A*n)) := by
  have hi : IntegrableOn z.relative (closedCube r) :=
    z.continuous_relative.continuousOn.integrableOn_compact isCompact_Icc
  have hp : IntegrableOn z.pulse (closedCube r) := by
    rw [z.pulse_eq]
    exact hi.indicator z.domain_measurable
  have hs : ∏ i,z.sizes i ≤ ((1+C)*(n:ℝ)^2)^(r+3) := by
    have ht := prod_le_prod₀ (s:=univ) (fun i _ => (z.sizes_pos i).le)
      (fun i _ => z.size_upper hC hd i)
    simpa only [prod_const,card_univ,Fintype.card_fin] using ht
  rw [fullMass,centralMass,z.pulse_integral,← smul_sub,← integral_sub hi hp,norm_smul,
    Real.norm_eq_abs,abs_of_pos (prod_pos fun i _ => z.sizes_pos i)]
  have hf : volume (closedCube r) < ⊤ := isCompact_Icc.measure_lt_top
  have hbound := norm_setIntegral_le_of_norm_le_const hf (f:=fun v => z.relative v-z.pulse v)
    (z.outer_bound h hv hC hd)
  refine (mul_le_mul hs hbound (norm_nonneg _) (by have := zero_lt_one.trans_le hC; positivity)).trans_eq ?_
  rw [outerPower,outerLimit,pow_add (n:ℝ),mul_pow (1+C) ((n:ℝ)^2),
    mul_pow (1+π*(1+C)) ((n:ℝ)^2),pow_mul (n:ℝ) 2,pow_mul (n:ℝ) 2]
  ac_rfl

theorem sizes_prod_pos : 0 < ∏ i,z.sizes i := prod_pos fun i _ => z.sizes_pos i

def prefactor := exp (adjustment x z.v)*z.leading /
    ((2*π)^(r+3)*(∏ i,z.sizes i))

theorem prefactor_pos (h : z.Regular A) : 0 < z.prefactor :=
  div_pos (mul_pos (exp_pos _) (z.leading_pos h)) (mul_pos (by positivity) z.sizes_prod_pos)

theorem mass_split (h : z.Regular A) :
    z.mass = z.prefactor * z.fullMass.re := by
  have he := z.mass_integral
  rw [setIntegral_congr_set (cube_ae r)] at he
  simp_rw [z.centered_relative h] at he
  change _ = exp _ * (∫ v in closedCube r, (z.leading:ℂ)*z.relative v).re at he
  rw [integral_const_mul,Complex.re_ofReal_mul] at he
  rw [prefactor,fullMass,Complex.real_smul,Complex.re_ofReal_mul]
  have hp := z.sizes_prod_pos
  field_simp
  linarith only [he]

end Saddle

variable {r : ℕ} {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
  {A C : ℝ}

theorem outside_vanish (h : ∀ᶠ t in atTop, (Z t).Regular A) (hs : Separated Z)
    (hN : Tendsto N atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t) :
    Tendsto (fun t => (Z t).fullMass-(Z t).centralMass) atTop (𝓝 0) := by
  have hc := Saddle.damping_pos (r:=r) h.exists.choose_spec.one
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (Saddle.outerPower r) (Saddle.damping r A) hc).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN)
  have hl := ht.const_mul (Saddle.outerLimit r C)
  simp only [Function.comp_def,rpow_natCast,mul_zero] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [h,hs.eventually_narrow,hd] with t ht hn hD
  exact (Z t).full_bound ht hn hC hD

theorem full_limit (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z) (hs : Separated Z)
    (hN : Tendsto N atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t)
    {q : Phases r → ℝ} (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    Tendsto (fun t => (Z t).fullMass) atTop (𝓝 (Complex.ofReal (∫ v,exp (-q v)))) := by
  have hh := (outside_vanish h hs hN hC hd).add (central_limit h hg hs hq)
  simpa only [sub_add_cancel,zero_add] using hh

end
end Foulkes.FixedScale.LargeBox
