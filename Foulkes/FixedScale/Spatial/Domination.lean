import Foulkes.FixedScale.Spatial.EndWindow
import Foulkes.FixedScale.Spatial.Inversion

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}
open Diagonal Sample
open LargeBox (window atomPhase)
open MeasureTheory

namespace Sample
variable (x : Sample r) (joint : Bool)

theorem psi_continuous : Continuous (x.psi joint) := by
  unfold psi countPhase
  split <;> fun_prop

theorem phi_continuous : Continuous (x.phi joint) := by
  apply continuous_pi
  intro i
  simp only [phi,angle,scale_eval];fun_prop

theorem phase_measurable : Measurable (x.z.localLog joint) := by
  have hp := (x.psi_continuous joint).measurable
  have hh := (x.phi_continuous joint).measurable
  change Measurable fun v => Box.centeredLog (parts (r+2) x.d 2) x.u (pad x.z.v)
    (x.psi joint v) (pad (x.phi joint v))
  simp only [Box.centeredLog,pad_logAt,logAt,LargeBox.AtomLog.linear,LargeBox.AtomLog.value,
    LargeBox.AtomLog.density,LargeBox.AtomLog.arg]
  fun_prop

theorem principal_measurable (B : Finset (Fin (r+2))) :
    Measurable (x.principal joint B) := by
  have hm : MeasurableSet (x.inversionDomain joint) :=
    (measurableSet_Ioc.preimage (x.psi_continuous joint).measurable).inter
      ((MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).preimage
        (x.phi_continuous joint).measurable)
  apply Measurable.indicator _ hm
  have hp := (x.psi_continuous joint).measurable
  have hh := (x.phi_continuous joint).measurable
  have hl := x.phase_measurable joint
  have hk : Measurable (kept B) := by
    apply Measurable.of_eval
    intro i
    simp only [kept,blank]
    split <;> fun_prop
  have hw : Measurable (x.inversionWeylRatio joint) := by
    unfold inversionWeylRatio
    simp only [← edges_prod,inversionPoint]
    fun_prop
  have hs : Measurable (x.inversionSingletonRatio joint) := by
    unfold inversionSingletonRatio
    cases joint <;> simp only [inversionSingletons,inversionPoint,ite_true,
      Bool.false_eq_true,ite_false] <;> fun_prop
  have hpad : Measurable (padding (r:=r) joint) := by
    unfold padding;split <;> fun_prop
  unfold principalIntegrand chord inversionPhase
  fun_prop

theorem singleton_ratio_bound (v : Phases r) (hφ : x.Inside (1+‖v‖^2) (x.phi joint v)) :
    ‖x.inversionSingletonRatio joint (x.phi joint v)‖ ≤
      (legCost*(1+‖v‖^2))^(r+2) := by
  have hp : base x.z.v ∈ Walls.disk x.z.v (slack x.z.v) 1 := by
    intro i
    simpa only [base,sub_self,norm_zero,one_mul] using (slack_pos x.z.neg i).le
  have hs := x.singletons_bound joint hp (le_add_of_nonneg_right (sq_nonneg _)) hφ
  have he : leg (x.phi joint v) (base x.z.v) = x.inversionPoint (x.phi joint v) := by
    funext i;simp [leg,base,inversionPoint,inversionRadius,chord]
  rw [he] at hs
  rwa [inversionSingletonRatio,norm_div,Complex.norm_real,norm_eq_abs,
    abs_of_pos (x.inversionSingletons_pos _),div_le_iff₀ (x.inversionSingletons_pos _)]

end Sample

theorem Profile.envelope (h : Profile s B L) (hr : Regime s M) (hc : CountWindow s joint)
    (hd : HeadRoom s joint) (N : ℕ) :
    ∃ C > 0, ∀ᶠ t in atTop, ∀ v, ‖(s t).principal joint B v‖ ≤ C/(1+‖v‖^2)^N := by
  obtain ⟨K,hK,he⟩ := eventually_localLog_polynomial_envelope
    (fun t => (s t).z) joint hr.large hr.tilt (fun hj => (hc.neg hj).and (hd hj))
      hc.spread (N+(r+2))
  obtain ⟨D,hD,hh⟩ := h.tail_product_bound hr joint
  have := zero_lt_one.trans_le legCost_ge
  refine ⟨K*D*legCost^(r+2),by positivity,?_⟩
  filter_upwards [he,hh,h.inside hr joint] with t he ht hi v
  by_cases hv : v ∈ (s t).inversionDomain joint
  · rw [Sample.principal,Set.indicator_of_mem hv,principalIntegrand]
    simp only [norm_mul,norm_chord,mul_one,Complex.norm_real,norm_eq_abs,
      abs_of_pos (padding_pos joint v)]
    have hu := he v ((s t).domain_cube _ _ hv)
    rw [rpow_neg (by positivity),rpow_natCast,← div_eq_mul_inv] at hu
    rw [mul_right_comm,mul_right_comm _ _ (padding joint v)]
    refine (mul_le_mul (mul_le_mul hu (ht _) (norm_nonneg _) (by positivity))
      ((s t).singleton_ratio_bound joint v (hi v)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add,mul_pow]
    field_simp
  rw [Sample.principal,Set.indicator_of_notMem hv,norm_zero]
  positivity

theorem integrable_weight (C : ℝ) {N : ℕ} (hN : r+3 < 2*N) :
    Integrable (fun v : Phases r => C/(1+‖v‖^2)^N) := by
  convert integrable_polynomial_envelope (r:=r) C hN using 1
  funext v
  rw [rpow_neg (by positivity),rpow_natCast,div_eq_mul_inv]

end
end Foulkes.FixedScale.Spatial
