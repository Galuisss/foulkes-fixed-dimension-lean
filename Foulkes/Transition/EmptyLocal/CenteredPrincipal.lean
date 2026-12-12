import Foulkes.Transition.EmptyLocal.PrincipalAt

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Topology Spatial Spatial.Sample
open LargeBox (Phases atomPhase jump)
open LargeBox.Saddle (chord)
open scoped Classical
noncomputable section

variable {r : ℕ}

def centeredAmplitude (s : Sample r) (T : Phases r → ℂ) (v : Phases r) : ℂ :=
  Complex.exp (T v + Complex.I*(∑ i, s.phi false v i:ℝ))

theorem norm_centeredAmplitude (s : Sample r) (T : Phases r → ℂ) (v : Phases r) :
    ‖centeredAmplitude s T v‖ = exp (T v).re := by
  rw [centeredAmplitude,Complex.norm_exp,Complex.add_re]
  simp [Complex.mul_re]

/-- Restoring the one-unit extraction phase turns the centered frozen
logarithm into precisely the Poisson coefficient integrand. -/
theorem centeredAmplitude_limit {s : ℕ → Sample r} {B : Finset (Fin (r+2))}
    {L : Fin (r+2) → ℕ} {M : ℝ} (h : Profile s B L) (hr : Regime s M)
    (T : ℕ → Phases r → ℂ) (v : Phases r) {q : ℝ}
    (hT : Tendsto (fun t => T t v) atTop (𝓝 (-(q:ℂ)+jumpSum B L v))) :
    Tendsto (fun t => centeredAmplitude (s t) (T t) v) atTop
      (𝓝 ((exp (-q):ℂ)*∏ i ∈ offset B,Complex.exp (atomPhase (labels L) v i))) := by
  have hc : CountWindow s false :=
    ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩
  have hO := h.offset_limit hr hc v
  have ho := ((Complex.continuous_ofReal.tendsto _).comp hO).const_mul Complex.I
  have ht := (hT.add ho).cexp
  have he : jumpSum B L v + Complex.I*(∑ i ∈ B,tailPhase L v i:ℝ) =
      ∑ i ∈ offset B, atomPhase (labels L) v i := by
    rw [jumpSum,offset,sum_map,Complex.ofReal_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [emb_succ,atomPhase,label_succ,LargeBox.tailPhase,tailPhase,jump]
    push_cast
    ring
  rw [add_assoc,he,Complex.exp_add,Complex.exp_sum,← Complex.ofReal_neg,← Complex.ofReal_exp] at ht
  simpa only [centeredAmplitude,Function.comp_def,inversionPhase,ite_false,Bool.false_eq_true,zero_mul,zero_add] using ht

end
end Foulkes.FixedScale.Transition.EmptyLocal
