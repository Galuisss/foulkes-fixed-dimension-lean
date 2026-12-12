import Foulkes.Transition.Assembly.Range
import Foulkes.Transition.ActiveReal.Critical
import Foulkes.FixedScale.Spatial.Coefficients

namespace Foulkes.FixedScale.Transition.Assembly
open Finset Filter Topology Real Spatial ActiveReal ActiveGapReal
noncomputable section
variable {r : ℕ} {q : CaseSequence r} {n : ℕ → ℕ} {s : ℕ → Sample r} {M : ℝ}

theorem Active.tests (h : RangeData q) (ha : Active q) {N : ℕ → ℕ}
    (hN : ∀ τ > (0:ℝ), ∀ᶠ t in atTop, (N t:ℝ) ≤ (1+τ)*(q t).a) : UpperTests q N := by
  rcases ha with hs|⟨hs,hr⟩
  · exact upperTests_of_short_horizon q N h.large h.normal h.small h.colors h.horizon hs
      ⟨1+1,by norm_num,hN 1 zero_lt_one⟩
  exact upperTests_of_reference_active q N h.large h.normal h.small h.colors h.scale h.horizon hs hr hN

structure PointBounds (q : Configuration r) (x : Sample r) (C p : ℝ) : Prop where
  volume : Spatial.volume x.z.v ≤ C*q.scale
  head : q.aScale ≤ C*(width x.z.v 0-1)
  width : Spatial.width x.z.v 0 ≤ C*q.aScale
  short : ∀ i ≠ 0, Spatial.width x.z.v i ≤ C*colorScale q
  colored : p*q.scale ≤ positiveMean q.a x.u x.z.v

private theorem positive_anchor {q : Configuration r} (x : Sample r)
    {C : ℝ} (hc : 0 < C) (hd : x.d = q.a) (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u)
    (hv : q.scale ≤ C*volume x.z.v) (hk : 1/C ≤ exp (x.z.v 1)) :
    exp (-M+2*(2*log (exp (-1))-2*((r+2:ℝ)*(1+2))))*(1/C)/(2^(r+2)*C)*q.scale ≤
      positiveMean q.a x.u x.z.v := by
  rw [← hd]
  refine le_trans ?_ (positiveMean_lower x.z hw hm hk)
  have he : x.z.box.floorMass M 2 (exp (-1)) =
      exp (-M+2*(2*log (exp (-1))-2*((r+2:ℝ)*(1+2)))) := by
    simp [Box.Rectangle.floorMass,Box.Rectangle.baseExponent,Saddle.box,filled]
  rw [he]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ exp
    (-M+2*(2*log (exp (-1))-2*((r+2:ℝ)*(1+2))))*(1/C)/(2^(r+2)*C))).trans_eq ?_
  field_simp

namespace Target
variable (h : RangeData q) (y : Target q n s M)
include h y

theorem regime : Regime s M := by
  refine ⟨tendsto_atTop_mono' atTop ?_ h.a_large,y.tilt.mono fun _ ht => ht.1,
    Eventually.of_forall fun t => (s t).order⟩
  filter_upwards [y.hits] with t ht
  rw [ht.loads,loads_head]
  exact (h.normal t).1.le.trans (le_add_of_nonneg_right (by positivity))

theorem geometry : ∃ C p : ℝ, 0 < C ∧ 0 < p ∧
    ∀ᶠ t in atTop, PointBounds (q t) (s t) C p := by
  obtain ⟨K,hK,hk⟩ := h.colors
  obtain ⟨C,hC,hg⟩ := saddle_geometry r M hK
  refine ⟨C,exp (-M+2*(2*log (exp (-1))-2*((r+2:ℝ)*(1+2))))*(1/C)/(2^(r+2)*C),
    hC,by positivity,?_⟩
  filter_upwards [y.hits,(y.regime h).regular,hk] with t ht hr hk
  let hs : Saddle (s t).d (loads (q t)) (s t).u :=
    ⟨(s t).z.v,(s t).z.count,(s t).z.neg,(s t).z.strict,(s t).z.fits,
      fun i => ((s t).z.eqs i).trans (congrFun ht.loads i)⟩
  have hw : 2^(r+3) < loads (q t) 0 := by rw [← ht.loads];exact hr.1
  obtain ⟨hlo,hv,ha,hh,hc,hk⟩ := hg _ hs (h.normal t) hk hw hr.2
  exact ⟨hv,ha,hh,hc,positive_anchor _ hC ht.degree hr.1 hr.2 hlo hk⟩

theorem room (K : ℝ) :
    ∀ᶠ t in atTop, K*width (s t).z.v 0 ≤ ((s t).d:ℝ) := by
  obtain ⟨C,p,_,_,hg⟩ := y.geometry h
  filter_upwards [y.hits,hg,h.H_large.eventually_ge_atTop (|K| *C)] with t ht hg hh
  have hu := (le_div_iff₀ (h.a_scale_pos t)).mp hh
  conv_rhs => rw [ht.degree]
  exact (mul_le_mul (le_abs_self K) hg.width ((s t).z.width_pos _).le (abs_nonneg K)).trans
    (by rw [← mul_assoc];exact hu)

theorem head_pole :
    Tendsto (fun t => width (s t).z.v 0*(1-exp (s t).u)) atTop atTop := by
  obtain ⟨C,p,hC,_,hg⟩ := y.geometry h
  have he := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp h.a_large).atTop_div_const hC
  refine tendsto_atTop_mono' atTop ?_ he
  filter_upwards [hg,h.A_lower,y.pole (1/4) (by norm_num)] with t ht hw hp
  rw [div_le_iff₀ hC]
  change ((q t).a:ℝ)^(1/4:ℝ) ≤ _
  rw [show (1/4:ℝ) = 1/2+ -(1/4) by norm_num,rpow_add (q t).a_pos]
  have ha := hw.trans (ht.head.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC.le))
  exact (mul_le_mul ha hp (rpow_nonneg (q t).a_pos.le _)
    (mul_nonneg hC.le ((s t).z.width_pos _).le)).trans_eq (by ring)

theorem window : CountWindow s true ∧ HeadRoom s true := by
  have hr := y.regime h
  have ht : Tendsto (fun t => width (s t).z.v 0*(-(s t).u)) atTop atTop :=
    tendsto_atTop_mono (fun t => mul_le_mul_of_nonneg_left
      (by linarith only [add_one_le_exp (s t).u]) ((s t).z.width_pos _).le) (y.head_pole h)
  have hh := Saddle.countPole_mul_sqrt_variance_tendsto (fun t => (s t).z)
    (zero_lt_one.trans_le y.pos) hr.large y.tilt ht (y.room h _)
  refine ⟨⟨fun _ => y.tilt.mono fun _ ht => ht.2,fun _ => hh,fun _ => ?_⟩,fun _ => y.room h _⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [y.hits] with t ht
  rw [ht.mean,ht.count,sub_self,zero_div]

theorem polynomial :
    ∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2 := by
  filter_upwards [y.hits,h.small.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    h.a_large.eventually_ge_atTop (r+2:ℝ)] with t ht hm ha
  rw [ht.loads,ht.degree,loads_head]
  have hv : 1 ≤ ((q t).a:ℝ) := by exact_mod_cast (show 1 ≤ (q t).a by have := (q t).a_ge_two;omega)
  have hu := (div_le_iff₀ (sq_pos_of_pos (q t).a_pos)).mp hm
  nlinarith only [hu,ha,Nat.cast_nonneg (α:=ℝ) r]

end Target
end
end Foulkes.FixedScale.Transition.Assembly
