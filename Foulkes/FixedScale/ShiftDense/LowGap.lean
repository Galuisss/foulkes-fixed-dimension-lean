import Foulkes.FixedScale.Spatial.Coefficients
import Foulkes.FixedScale.ShiftSparse.Configuration

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Equiv
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u)

theorem swap_energy (i j : Fin (r+2)) :
    energy (parts (r+2) d 2) u z.v u (z.v ∘ swap i j) =
      2*(z.v i-z.v j)*(w i-w j) := by
  simp only [energy_eq,sub_self,zero_mul,zero_add,load_relabel,z.eqs,Function.comp_apply]
  by_cases he : i = j
  · subst j;simp
  rw [← sum_subset (subset_univ ({i,j} : Finset (Fin (r+2)))),sum_pair he,
    swap_apply_left,swap_apply_right]
  · ring
  intro k _ hk
  simp only [mem_insert,mem_singleton,not_or] at hk
  rw [swap_apply_of_ne_of_ne hk.1 hk.2,sub_self,zero_mul]

/-- A small relative difference of two loads controls the difference
of their log radii on the scale of the larger width. -/
theorem near_load {i j : Fin (r+2)} (hij : i ≤ j) (hw : 2^(r+3) < w 0)
    (hm : -M ≤ u) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : 64*(w i-w j) ≤ ε*(sensitivity r M*w i)) :
    -z.v j ≤ (1+ε)*(-z.v i) := by
  let D := z.v i-z.v j
  have hd : 0 ≤ D := sub_nonneg.mpr (z.strict.antitone hij)
  let b := (steps z.v i:ℝ)*D
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) hd
  have hh := z.compare_energy_at z.count (v:=z.v ∘ swap i j)
    (fun k => z.neg _) hw hm i
  rw [z.swap_energy,Function.comp_apply,swap_apply_left,abs_of_nonneg hd] at hh
  have hp := mul_pos (sensitivity_pos r M) (z.weight_pos i)
  have ht : 2*b ≤ ε := by
    rcases hd.eq_or_lt with hz|hz
    · simp [b,← hz,he]
    have hx : sensitivity r M*w i * b ≤ 4*(w i-w j)*(4+2*b) := by
      apply le_of_mul_le_mul_right _ hz
      have hu := mul_le_mul_of_nonneg_right (z.support_lower M i) (mul_nonneg hb hd)
      unfold b D at *
      linarith only [hu,hh]
    have hc := hsmall.trans (mul_le_of_le_one_left hp.le he')
    apply le_of_mul_le_mul_left _ hp
    linarith only [hx,hsmall,mul_le_mul_of_nonneg_right hc hb,mul_nonneg hp.le hb]
  have hu : width z.v i*D ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_steps z.neg i) hd).trans (by rw [mul_assoc];exact ht)
  have hg := (inv_mul_le_iff₀ (slack_pos z.neg i)).mp
    (show (slack z.v i)⁻¹*D ≤ ε from hu)
  unfold D at hg
  linarith only [hg,mul_le_mul_of_nonneg_right (slack_le z.v i) he]

end
end Foulkes.FixedScale.Spatial.Saddle

namespace Foulkes.FixedScale.ShiftDense
open Finset Filter Topology Real Foulkes.Finite Parts Spatial ShiftSparse
noncomputable section
variable {r : ℕ}

/-- The first drop of size n admits a removable strip in one row.
Its height differs from the first one by at most the sum of earlier drops. -/
theorem strip_near_top {t n : ℕ} {μ : Fin (t+1) → ℕ} (hm : Antitone μ)
    (hh : (t+1)*n ≤ μ 0) :
    ∃ σ i, Horizontal μ σ n ∧ rowLift σ i n = μ ∧ n ≤ μ i-σ i ∧ μ 0 ≤ σ i+(t+1)*n := by
  let P := fun i : Fin (t+1) => μ 0 ≤ μ i+i.val*n
  obtain ⟨i,hi,hmax⟩ := exists_max_image (univ.filter P) id
    ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [P]⟩⟩
  have he : μ 0 ≤ μ i+i.val*n := (mem_filter.mp hi).2
  have hi' : i.val*n+n ≤ (t+1)*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  have hn : n ≤ μ i := by omega
  let σ := fun k => μ k-if k=i then n else 0
  have hr : rowLift σ i n = μ := by
    funext k;unfold rowLift σ
    by_cases h : k=i
    · subst k;simp [Nat.sub_add_cancel hn]
    simp [h]
  have hl (k) : σ k ≤ μ k := Nat.sub_le _ _
  have hu (k : Fin t) : μ k.succ ≤ σ k.castSucc := by
    by_cases hk : k.castSucc = i
    · by_contra! h
      have hh : id k.succ ≤ id i := hmax _ (mem_filter.mpr ⟨mem_univ _,by
        unfold P
        rw [show k.succ.val = i.val+1 by rw [← hk];rfl, Nat.succ_mul]
        simp only [σ,hk,ite_true] at h
        omega⟩)
      exact (Fin.castSucc_lt_succ : k.castSucc < k.succ).not_ge (by rw [hk];exact hh)
    simpa only [σ,hk,ite_false,Nat.sub_zero] using hm (Fin.castSucc_lt_succ : k.castSucc < k.succ).le
  refine ⟨σ,i,⟨Fin.antitone_iff_succ_le.mpr fun k => (hl _).trans (hu k),hl,hu,?_⟩,hr,?_,?_⟩
  · rw [← rowLift_sum σ i n,hr]
  all_goals simp only [σ,ite_true];omega
end
end Foulkes.FixedScale.ShiftDense
