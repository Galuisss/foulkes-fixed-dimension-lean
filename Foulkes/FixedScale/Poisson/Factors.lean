import Foulkes.FixedScale.Poisson.Average

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {i j : Fin (r+3)} {A : ℝ}

def tailRatio (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) (i j : Fin (r+3)) :=
  if i ∈ B then ((L j:ℝ)+1)/((L i:ℝ)+1) else 0

theorem TailProfile.tailRatio_lt (h : TailProfile s B L) (hij : i < j) :
    tailRatio B L i j < 1 := by
  unfold tailRatio
  split_ifs with hi
  · apply (div_lt_one (by positivity)).mpr
    have hj := h.last hi hij.le
    exact add_lt_add_left (Nat.cast_lt.mpr (h.strict hi hj hij)) _
  · exact zero_lt_one

theorem TailProfile.ratio_limit (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hz : ∀ᶠ t in atTop, (Z t).Regular A)
    (hj : j ∈ B) (i) :
    Tendsto (fun t => (Z t).quotientRadius i j) atTop (𝓝 (tailRatio B L i j)) := by
  unfold tailRatio
  split_ifs with hi
  · exact h.y_ratio ha hz hi hj
  exact h.cross_zero ha hz hi hj

theorem Saddle.pair_one {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (hz : z.Regular A) (v : Phases r) (hij : i < j) (hi : i ∉ B) (hj : j ∉ B) :
    z.frozenPair B v i j = 1 := by
  have ht := exp_lt_one_iff.mpr (sub_neg.mpr (z.v_strict hz hij))
  have he : (1:ℂ)-z.quotientRadius i j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  simp only [frozenPair,retained,hi,hj,ite_false,chord_zero,mul_one,div_self he]

theorem TailProfile.frozen_limit (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hz : ∀ᶠ t in atTop, (Z t).Regular A)
    (v : Phases r) (hij : i < j) :
    Tendsto (fun t => (Z t).frozenPair B ((Z t).scale v) i j) atTop (𝓝 (rootLimit B L v i j)) := by
  by_cases hj : j ∈ B
  · have hf (k : Fin (r+3)) : Tendsto (fun t => chord (retained B ((Z t).scale v) k)) atTop
        (𝓝 (if k ∈ B then chord (tailPhase L v k) else 1)) := by
      by_cases hk : k ∈ B
      · simp only [retained,hk,ite_true]
        have hc : Continuous chord := by unfold chord;fun_prop
        exact (hc.tendsto _).comp (h.phase_limit Z ha hk v)
      · simp [retained,hk]
    have ht := (Complex.continuous_ofReal.tendsto _).comp (h.ratio_limit ha hz hj i)
    have he : (1:ℂ)-tailRatio B L i j ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (h.tailRatio_lt hij).ne')
    have H := ((hf i).sub (ht.mul (hf j))).div ((tendsto_const_nhds (x:=(1:ℂ))).sub ht) he
    simp only [Function.comp_def,hj,ite_true] at H
    unfold frozenPair
    convert H using 2
    unfold rootLimit tailRatio
    by_cases hi : i ∈ B
    · simp only [hi,ite_true,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]
      have hn : (((L i:ℝ)+1):ℂ) ≠ 0 := by exact_mod_cast (show ((L i:ℝ)+1) ≠ 0 by positivity)
      symm
      rw [← mul_div_mul_left _ _ hn,mul_sub,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hn]
    · simp [hi]
  · have hi : i ∉ B := fun hi => hj (h.last hi hij.le)
    rw [rootLimit,ite_eq_right hi]
    exact tendsto_const_nhds.congr' (hz.mono fun t ht => ((Z t).pair_one ht _ hij hi hj).symm)

end
end Foulkes.FixedScale.LargeBox
