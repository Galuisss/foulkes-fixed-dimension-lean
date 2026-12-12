import Foulkes.Transition.MixedReferencePressure
import Foulkes.Transition.ReferenceLoadShell
import Foulkes.Transition.EmptyCountPole

namespace Foulkes.FixedScale.Transition

open Finset Real Set Spatial
open scoped BigOperators
noncomputable section

/-- At a finite degree-a reference point, the correct mixed count
center solves the count equation exactly. Its spatial residual is
controlled by the explicit shell, tilt and numerator terms. -/
theorem exists_reference_count_with_load_error {r : ℕ} (x : Configuration r)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0) (hsort : Antitone w)
    {t J : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hJ : 0 ≤ J) (hJa : J < (x.a:ℝ)+1)
    (hsmall : exp (w 0*((x.a:ℝ)-J+1)) ≤ 1/2)
    (hcap : exp (w 0*(x.a:ℝ)) ≤ 1/2)
    (hmean : interpolatedCountMean x.a x.b (fun i => exp (w i)) t 0 ≤ J) :
    ∃ s ∈ Icc (0:ℝ) J,
      let v := w 0
      let ξ := interpolatedCountTilt x.a x.b v t s
      let w' := fun i => w i-v/2
      ξ ≤ 0 ∧ s = interpolatedCountMean x.a x.b (fun i => exp (w i)) t ξ ∧
      ∀ k,
        |mixedSpatialLoad x t s ξ w k - load (parts (r+2) x.a 1) 0 w k| ≤
          t*(2*exp ((v/2)*(x.a:ℝ))*(exp (w' k)*width w' k*volume w')) +
          (-ξ)*((1-t)*positiveSpatialCurvature x.a w 0 k+t*positiveSpatialCurvature x.b w 0 k) +
          if k=0 then ((1-t)*(4*exp ((v/2)*((x.b:ℝ)-s+1)))+
            t*(4*exp ((v/2)*((x.a:ℝ)-s+1)))) / ((-v)*(1-exp (v/2))) else 0 := by
  have hconv {d : ℕ} (α : PositiveAlphabet r d) : positiveWeight (fun i => exp (w i)) α < 1 := by
    have h := positiveWeight_le_firstColor w hw hsort (ξ:=0) le_rfl α
    rw [exp_zero,one_mul] at h
    exact h.trans_lt (exp_lt_one_iff.mpr (hw _))
  obtain ⟨s,hs,_⟩ := existsUnique_stationary_count x.a_le_b (hw 0) ht hJ hJa
    (fun i => exp (w i)) (fun _ => (exp_pos _).le) hconv hconv hmean
  refine ⟨s,hs.1,?_⟩
  dsimp only
  let ξ := interpolatedCountTilt x.a x.b (w 0) t s
  have hsa := hs.1.2.trans_lt hJa
  have hab : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
  have hsb : s < (x.b:ℝ)+1 := hsa.trans_le (by linarith only [hab])
  have hξ : ξ ≤ 0 := add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (axisCountDeriv_nonpos (hw 0) x.a x.b hsb))
    (mul_nonpos_of_nonneg_of_nonpos ht.1 (axisCountDeriv_nonpos (hw 0) x.b x.a hsa))
  have hS (n : ℕ) (hn : x.a ≤ n) : exp (w 0*((n:ℝ)-s+1)) ≤ 1/2 := by
    have H : (x.a:ℝ) ≤ n := by exact_mod_cast hn
    refine (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (hw 0).le)).trans hsmall
    linarith only [H,hs.1.2]
  refine ⟨hξ,hs.2,fun k => ?_⟩
  have hD := mixedReferenceLoad_sub_mixedSpatialLoad_le x t s ξ w hw hξ ht.1 ht.2 hsa hsb
    (hS _ le_rfl) (hS _ x.a_le_b) k
  have hB := referenceLoad_degree_increment_le x.a_le_b (u:=0) le_rfl w hw hsort hcap k
  let U := load (parts (r+2) x.a 1) 0 w k
  let V := load (parts (r+2) x.b 1) 0 w k
  let D := mixedReferenceLoad x t w k-mixedSpatialLoad x t s ξ w k
  have he : mixedSpatialLoad x t s ξ w k - U = t*(V-U)-D := by
    unfold D U V mixedReferenceLoad
    ring
  rw [he]
  have htri := abs_sub_le (t*(V-U)) 0 D
  simp only [sub_zero,zero_sub,abs_neg] at htri
  refine htri.trans ?_
  rw [abs_of_nonneg (mul_nonneg ht.1 hB.1),abs_of_nonneg hD.1]
  simp only [zero_add] at hB
  linarith only [mul_le_mul_of_nonneg_left hB.2 ht.1,hD.2]

end
end Foulkes.FixedScale.Transition
