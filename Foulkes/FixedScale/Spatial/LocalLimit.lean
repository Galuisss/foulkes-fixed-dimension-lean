import Foulkes.FixedScale.Spatial.InversionKernel

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}

/-- Joint inversion takes place on the scale of the true count variance. -/
structure CountWindow (s : ℕ → Sample r) (joint : Bool) : Prop where
  neg : joint = true → ∀ᶠ t in atTop, (s t).u < 0
  spread : joint = true → Tendsto (fun t => Box.countPole (s t).u*√(s t).z.variance) atTop atTop
  near : joint = true → Tendsto (fun t => ((s t).z.countMean-((s t).n:ℝ))/√(s t).z.variance)
    atTop (𝓝 0)

theorem CountWindow.comp (h : CountWindow s joint) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    CountWindow (s ∘ φ) joint :=
  ⟨fun hj => hφ.tendsto_atTop.eventually (h.neg hj),fun hj => (h.spread hj).comp hφ.tendsto_atTop,
    fun hj => (h.near hj).comp hφ.tendsto_atTop⟩

def cut (P : Finset (Fin (r+2))) (v : Phases r) : Phases r :=
  Fin.cons (v 0) (blank P (angle v))

theorem log_cut (x : Sample r) (joint : Bool) (P : Finset (Fin (r+2))) (v : Phases r) :
    x.z.localLog joint (cut P v) =
      Box.centeredLog (parts (r+2) x.d 2) x.u (pad x.z.v) (x.psi joint v)
        (pad (blank P (x.phi joint v))) := by
  have he : x.phi joint (cut P v) = blank P (x.phi joint v) := by
    funext i
    by_cases hi : i ∈ P <;> simp [Sample.phi,angle,cut,scale_eval,blank,hi]
  have hp : x.psi joint (cut P v) = x.psi joint v := by
    simp [Sample.psi,countPhase,cut,scale_eval]
  rw [← he,← hp];rfl

def jumpSum (P : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ) (v : Phases r) :=
  ∑ i ∈ P, (((L i:ℝ)+1):ℂ)*jump (tailPhase L v i)

theorem Profile.jump_limit (joint : Bool) (h : Profile s B L) (hr : Regime s M) (v : Phases r)
    (P : Finset (Fin (r+2))) (hP : P ⊆ B) :
    Tendsto (fun t => (s t).z.localLog joint v - (s t).z.localLog joint (cut P v))
      atTop (𝓝 (jumpSum P L v)) := by
  induction P using Finset.induction_on with
  | empty =>
    have he : cut ∅ v = v := by
      funext i;cases i using Fin.cases <;> simp [angle,cut,blank]
    simp [he,jumpSum]
  | @insert i P hi ih =>
    have hh := ih (Subset.trans (subset_insert _ _) hP)
    have hj := hP (mem_insert_self _ _)
    have hu : Continuous jump := by unfold jump chord;fun_prop
    have hv := ((hu.tendsto _).comp (h.phi_limit joint hr v hj)).const_mul (((L i:ℝ)+1):ℂ)
    have he : Tendsto (fun t => (s t).z.localLog joint (cut P v) -
        (s t).z.localLog joint (cut (insert i P) v) -
        (((L i:ℝ)+1):ℂ)*jump ((s t).phi joint v i)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (h.jumpBudget_zero joint hr v (insert i P) hj)
      filter_upwards [(h.radius_zero hr hj).eventually (ge_mem_nhds
        (by norm_num : (0:ℝ) < 1/2))] with t ht
      rw [log_cut,log_cut,← h.frozen i hj t]
      simpa only [Complex.ofReal_add,Complex.ofReal_one] using
        (s t).z.jump_insert P ((s t).phi joint v) ((s t).psi joint v) i hi ht
    have ht := hh.add (he.add hv)
    simpa only [Function.comp_def,zero_add,sub_add_cancel,sub_add_sub_cancel,
      jumpSum,sum_insert hi,add_comm (_ * jump _)] using ht

theorem Profile.local_limit (h : Profile s B L) (hr : Regime s M) (hc : CountWindow s joint)
    (v : Phases r) {q : ℝ}
    (hq : Tendsto (fun t => (s t).z.halfForm joint (cut B v)) atTop (𝓝 q)) :
    Tendsto (fun t => (s t).z.localLog joint v) atTop (𝓝 (-(q:ℂ)+jumpSum B L v)) := by
  let y := cut B v
  have ht (i : Fin (r+2)) : Tendsto (fun t => thirdFactor r M*|y i.succ|^3/√((s t).z.mass i))
      atTop (𝓝 0) := by
    by_cases hi : i ∈ B
    · simp [y,cut,blank,hi]
    exact (tendsto_const_nhds (x:=thirdFactor r M*|y i.succ|^3)).div_atTop
      (tendsto_sqrt_atTop.comp (h.mass_grows hr hi))
  have hv : Tendsto (fun t => (s t).z.countError joint y) atTop (𝓝 0) := by
    by_cases hj : joint = true
    · simp only [countError,hj,ite_true]
      exact (tendsto_const_nhds (x:=2*|y 0|^3)).div_atTop (hc.spread hj)
    simp [countError,hj]
  have hu := (hv.add (tendsto_finsetSum univ fun i _ => ht i)).const_mul (2*(r+3:ℝ)^3)
  simp only [sum_const_zero,add_zero,mul_zero] at hu
  have he : Tendsto (fun t => (s t).z.localLog joint y + ((s t).z.halfForm joint y:ℂ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hu
    filter_upwards [hr.regular,eventually_all.mpr hc.neg] with t hr' hn
    exact (s t).z.local_taylor joint hn hr'.1 hr'.2 y
  have hk := (he.sub ((Complex.continuous_ofReal.tendsto _).comp hq)).add
    (h.jump_limit joint hr v B (Subset.refl _))
  simpa only [Function.comp_def,y,add_sub_cancel_right,zero_sub,add_sub_cancel] using hk

theorem Profile.offset_limit (h : Profile s B L) (hr : Regime s M) (hc : CountWindow s joint)
    (v : Phases r) :
    Tendsto (fun t => (s t).inversionPhase joint v) atTop (𝓝 (∑ i ∈ B, tailPhase L v i)) := by
  have hv : Tendsto (fun t => (if joint then (s t).z.countMean-((s t).n:ℝ) else 0)*
      (s t).psi joint v) atTop (𝓝 0) := by
    by_cases hj : joint = true
    · simpa only [Sample.psi,countPhase,scale_eval,sizes,Fin.cons_zero,countSize,hj,ite_true,
        div_mul_eq_mul_div,mul_div_assoc,zero_mul] using (hc.near hj).mul_const (v 0)
    simp [hj]
  have ht (i : Fin (r+2)) : Tendsto (fun t => (s t).phi joint v i) atTop
      (𝓝 (if i ∈ B then tailPhase L v i else 0)) := by
    split_ifs with hi
    · exact h.phi_limit joint hr v hi
    exact h.phi_zero joint hr v hi
  simpa only [Sample.inversionPhase,zero_add,← sum_filter,filter_mem_eq_inter,univ_inter]
    using hv.add (tendsto_finsetSum univ fun i _ => ht i)

end
end Foulkes.FixedScale.Spatial
