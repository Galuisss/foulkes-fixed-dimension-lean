import Foulkes.FixedScale.Spatial.PhaseSum

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i : Fin (r+2)} {M : ℝ} (joint : Bool)

def tailPhase (L : Fin (r+2) → ℕ) (v : Phases r) (i : Fin (r+2)) :=
  v i.succ/√((L i:ℝ)+1)

def Sample.psi (x : Sample r) (joint : Bool) (v : Phases r) :=
  countPhase joint (x.z.scale joint v)

def Sample.phi (x : Sample r) (joint : Bool) (v : Phases r) :=
  angle (x.z.scale joint v)

theorem Profile.phi_limit (h : Profile s B L) (hr : Regime s M) (v : Phases r) (hi : i ∈ B) :
    Tendsto (fun t => (s t).phi joint v i) atTop (𝓝 (tailPhase L v i)) := by
  simp only [Sample.phi,angle,scale_eval,sizes,Fin.cons_succ,lengths]
  have ht := (h.width_one hr hi).mul (h.mass_limit hr hi).sqrt
  rw [one_mul] at ht
  exact (tendsto_const_nhds (x:=v i.succ)).div ht (by positivity)

theorem Profile.scaled_phi_zero (h : Profile s B L) (hr : Regime s M)
    (v : Phases r) (hi : i ∉ B) :
    Tendsto (fun t => width (s t).z.v i*(s t).phi joint v i) atTop (𝓝 0) := by
  simp_rw [Sample.phi,angle_eval]
  exact (tendsto_const_nhds (x:=v i.succ)).div_atTop (tendsto_sqrt_atTop.comp (h.mass_grows hr hi))

theorem Profile.phi_zero (h : Profile s B L) (hr : Regime s M) (v : Phases r) (hi : i ∉ B) :
    Tendsto (fun t => (s t).phi joint v i) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ (show Tendsto
    (fun t => |width (s t).z.v i*(s t).phi joint v i|) atTop (𝓝 0) by
      simpa using (h.scaled_phi_zero joint hr v hi).abs)
  intro t
  rw [abs_mul,norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) ((width_ge (s t).z.neg i).trans (le_abs_self _))

theorem Regime.psi_zero (hr : Regime s M) (v : Phases r) :
    Tendsto (fun t => (s t).psi joint v) atTop (𝓝 0) := by
  cases joint
  · exact tendsto_const_nhds
  simp only [Sample.psi,countPhase,ite_true,scale_eval,sizes,Fin.cons_zero,countSize]
  exact (tendsto_const_nhds (x:=v 0)).div_atTop (tendsto_sqrt_atTop.comp hr.variance_grows)

theorem Profile.cost_zero (h : Profile s B L) (hr : Regime s M) (v : Phases r)
    (P : Finset (Fin (r+2))) :
    Tendsto (fun t => (s t).z.phaseCost ((s t).psi joint v) (blank P ((s t).phi joint v)))
      atTop (𝓝 0) := by
  have ht (i) : Tendsto (fun t => 2*exp ((s t).z.v i)*(width (s t).z.v i*
      |blank P ((s t).phi joint v) i|)) atTop (𝓝 0) := by
    by_cases hi : i ∈ P
    · simp [blank,hi]
    simp only [blank,hi,ite_false]
    by_cases hb : i ∈ B
    · simpa using ((h.radius_zero hr hb).const_mul 2).mul
        ((h.width_one hr hb).mul (h.phi_limit joint hr v hb).abs)
    have hg := ((h.scaled_phi_zero joint hr v hb).abs).const_mul 2
    rw [abs_zero,mul_zero] at hg
    apply squeeze_zero _ _ hg
    · intro t; exact mul_nonneg (by positivity) (mul_nonneg ((s t).z.width_pos i).le (abs_nonneg _))
    intro t
    rw [abs_mul,abs_of_pos ((s t).z.width_pos i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (mul_nonneg ((s t).z.width_pos _).le (abs_nonneg _))
      (exp_le_one_iff.mpr ((s t).z.neg i).le)) (by norm_num)
  simpa only [abs_zero,phaseCost,sum_const_zero,zero_add] using
    (hr.psi_zero joint v).abs.add (tendsto_finsetSum univ fun i _ => ht i)

theorem Profile.jumpBudget_zero (h : Profile s B L) (hr : Regime s M) (v : Phases r)
    (P : Finset (Fin (r+2))) (hi : i ∈ B) :
    Tendsto (fun t => (s t).z.jumpBudget i ((s t).psi joint v) (blank P ((s t).phi joint v)))
      atTop (𝓝 0) := by
  have hy := h.radius_zero hr hi
  have ht := ((hy.mul_const ((L i:ℝ)+1)).const_mul 4).add
    (((h.cost_zero joint hr v P).const_mul (Profile.bound M (L i) r)).const_mul 8)
  have he := ht.add (((hy.mul (h.width_one hr hi)).mul_const (Profile.bound M (L i) r)).const_mul 24)
  simp only [zero_mul,mul_zero,add_zero] at he
  apply squeeze_zero' _ _ he
  · filter_upwards with t
    have := (s t).z.phaseCost_nonneg ((s t).psi joint v) (blank P ((s t).phi joint v))
    have := amount_pos (s t).z.neg i
    have := (s t).z.width_pos i
    unfold jumpBudget;positivity
  filter_upwards [h.amount_le hr hi] with t hm
  simp only [jumpBudget,h.frozen i hi]
  have := (s t).z.width_pos i
  have := (s t).z.phaseCost_nonneg ((s t).psi joint v) (blank P ((s t).phi joint v))
  gcongr

end
end Foulkes.FixedScale.Spatial
