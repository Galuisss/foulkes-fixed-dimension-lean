import Foulkes.FixedScale.Poisson.Radius

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle
noncomputable section

variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
    {i j : Fin (r+3)} {A : ℝ}

theorem TailProfile.y_zero (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hi : i ∈ B) :
    Tendsto (fun t => exp ((Z t).v i)) atTop (𝓝 0) := by
  cases i using Fin.cases with
  | zero => exact (h.no_zero ha hi).elim
  | succ i =>
    apply squeeze_zero' (Eventually.of_forall fun _ => (exp_pos _).le) _
      (((h.weight_limit ha hi).const_mul (2*A)).div_atTop (count_grows Z ha))
    exact hz.mono fun t ht => (le_div_iff₀ (Z t).n_pos).mpr ((Z t).radius_times_n ht i)

theorem TailProfile.y_base (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hi : i ∈ B) :
    Tendsto (fun t => exp ((Z t).v i)*(Z t).baseSum) atTop (𝓝 ((L i:ℝ)+1)) := by
  have hw := h.weight_limit ha hi
  have he : Tendsto (fun t => weight (s t) i-exp ((Z t).v i)*(Z t).baseSum) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun t => 2*exp ((Z t).v i)*weight (s t) i)
      atTop (𝓝 0) from by simpa using ((h.y_zero ha hz hi).const_mul 2).mul hw)
    cases i using Fin.cases with
    | zero => exact (h.no_zero ha hi).elim
    | succ i => exact Eventually.of_forall fun t => by simpa using (Z t).bounded_radius i
  simpa using hw.sub he

theorem TailProfile.y_ratio (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hi : i ∈ B) (hj : j ∈ B) :
    Tendsto (fun t => (Z t).quotientRadius i j) atTop (𝓝 (((L j:ℝ)+1)/((L i:ℝ)+1))) := by
  have he := h.y_base ha hz hi
  apply ((h.y_base ha hz hj).div he (by positivity)).congr'
  filter_upwards [he.eventually (lt_mem_nhds (by positivity : 0 < (L i:ℝ)+1))] with t ht
  rw [Pi.div_apply,quotientRadius,exp_sub,mul_div_mul_right _ _ (right_ne_zero_of_mul (ne_of_gt ht))]

theorem TailProfile.cross_zero (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hi : i ∉ B) (hj : j ∈ B) :
    Tendsto (fun t => (Z t).quotientRadius i j) atTop (𝓝 0) := by
  have hu := h.y_zero ha hz hj
  have hv := ((h.weight_limit ha hj).const_mul (2*A)).div_atTop (h.weight_grows ha hi)
  have ht := hu.add hv
  rw [zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => (exp_pos _).le) _ ht
  cases j using Fin.cases with
  | zero => exact (h.no_zero ha hj).elim
  | succ j =>
    filter_upwards [hz] with t hreg
    change exp ((Z t).v j.succ - (Z t).v i) ≤ exp ((Z t).v j.succ)+ 2*A*weight (s t) j.succ/weight (s t) i
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    have hw := weight_pos (s t) i
    have hy := (Z t).lower_y i
    have hn := (Z t).radius_times_n hreg j
    have h₁ := mul_le_mul_of_nonneg_left hy (exp_pos ((Z t).v j.succ)).le
    have h₂ := mul_le_mul_of_nonneg_left hn (exp_pos ((Z t).v i)).le
    field_simp
    linarith only [h₁,h₂]

end
end Foulkes.FixedScale.LargeBox
