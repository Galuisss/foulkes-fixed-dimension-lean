import Foulkes.FixedScale.Poisson.Ratios
import Foulkes.FixedScale.Walls.Stability

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle
open scoped Classical
noncomputable section

variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
    {i : Fin (r+3)} {A : ℝ}

def tailPhase (L : Fin (r+3) → ℕ) (v : Phases r) (i : Fin (r+3)) :=
  v i / √((L i:ℝ)+1)

theorem TailProfile.size_limit (Z : ∀ t, Saddle (s t) (N t) (D t))
    (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop) (hi : i ∈ B) :
    Tendsto (fun t => (Z t).sizes i) atTop (𝓝 (√((L i:ℝ)+1))) := by
  have ht := (h.length_limit Z ha hi).mul (h.mass_limit Z ha hi).sqrt
  rw [one_mul] at ht
  cases i using Fin.cases with
  | zero => exact (h.no_zero ha hi).elim
  | succ i => exact ht

theorem TailProfile.phase_limit (Z : ∀ t, Saddle (s t) (N t) (D t))
    (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop) (hi : i ∈ B)
    (v : Phases r) :
    Tendsto (fun t => spatialPhase ((Z t).scale v) i) atTop (𝓝 (tailPhase L v i)) := by
  have ht := (tendsto_const_nhds (x:=v i)).div (h.size_limit Z ha hi) (by positivity)
  cases i using Fin.cases with
  | zero => exact (h.no_zero ha hi).elim
  | succ i => simp_rw [spatialPhase,Fin.cons_succ,scale_eval];exact ht

theorem TailProfile.budget_zero (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) {j : Fin (r+2)} (hj : j.succ ∈ B)
    (v : Phases r) (P : Finset (Fin (r+3))) :
    Tendsto (fun t => (Z t).poissonBudget j ((Z t).scale v 0)
      (blank P (spatialPhase ((Z t).scale v)))) atTop (𝓝 0) := by
  have hw := h.weight_limit ha hj
  have hn := count_grows Z ha
  have hu := (hw.const_mul (2*A)).mul (((((hw.const_mul (2*A)).const_mul 4).add
    (hw.const_mul 6)).div_atTop hn).add
    ((tendsto_const_nhds (x:=4*(|v 0|+∑ i,|v i|))).div_atTop (Real.tendsto_sqrt_atTop.comp hn)))
  simp only [add_zero,mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards with t
    have hw := weight_pos (s t) j.succ
    have hm : 0 ≤ (Z t).meanPhase ((Z t).scale v 0) (blank P (spatialPhase ((Z t).scale v))) :=
      add_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (weight_pos _ _).le)
    unfold poissonBudget; positivity
  · exact hz.mono fun t ht => (Z t).budget_bound ht v P j

theorem TailProfile.jump_limit (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (v : Phases r)
    (P : Finset (Fin (r+3))) (hP : P ⊆ B) :
    Tendsto (fun t => (Z t).centeredLog ((Z t).scale v 0) (spatialPhase ((Z t).scale v)) -
      (Z t).centeredLog ((Z t).scale v 0) (blank P (spatialPhase ((Z t).scale v)))) atTop
      (𝓝 (∑ i ∈ P, (((L i:ℝ)+1):ℂ)*jump (tailPhase L v i))) := by
  induction P using Finset.induction_on with
  | empty =>
    have he : blank (∅ : Finset (Fin (r+3))) = id := by funext v i; simp [blank]
    simp [he]
  | @insert i P hi ih =>
    have hh := ih (Subset.trans (subset_insert _ _) hP)
    have hj := hP (mem_insert_self _ _)
    have ht := (Complex.continuous_ofReal.tendsto _).comp (h.weight_limit ha hj)
    have hu : Continuous jump := by unfold jump chord;fun_prop
    have hv := ht.mul ((hu.tendsto _).comp (h.phase_limit Z ha hj v))
    cases i using Fin.cases with
    | zero => exact (h.no_zero ha hj).elim
    | succ j =>
      have he := squeeze_zero_norm (fun t => (Z t).jump_insert P (spatialPhase ((Z t).scale v))
        ((Z t).scale v 0) rfl j hi) (h.budget_zero ha hz hj v (insert j.succ P))
      have hl := hh.add (he.add hv)
      rw [sum_insert hi,add_comm (_ * jump _)]
      simpa only [Complex.ofReal_add,Complex.ofReal_one,Function.comp_def,zero_add,sub_add_cancel,sub_add_sub_cancel] using hl

end
end Foulkes.FixedScale.LargeBox
