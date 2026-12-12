import Foulkes.Transition.EmptyComplex.Center

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Finset Metric Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section

private theorem axisTilt_conj (a b : ℕ) (v s : ℂ) :
    complexAxisTilt a b (conj v) (conj s) = conj (complexAxisTilt a b v s) := by
  rw [complexAxisTilt,complexAxisTilt,map_mul,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  change Complex.exp (conj v*((b:ℂ)+i-conj s+1)) /
      (1-Complex.exp (conj v*((b:ℂ)+i-conj s+1))) =
    conj (Complex.exp (v*((b:ℂ)+i-s+1))/(1-Complex.exp (v*((b:ℂ)+i-s+1))))
  simp only [map_div₀,map_sub,map_one,← exp_conj,map_mul,map_add,map_natCast]

theorem tilt_conj (a b : ℕ) (t : ℝ) (v s : ℂ) :
    tilt a b t (conj v) (conj s) = conj (tilt a b t v s) := by
  simp only [tilt,axisTilt_conj,map_add,map_mul,map_sub,map_one,conj_ofReal]

theorem mean_conj {r : ℕ} (a b : ℕ) (t : ℝ) (p : Fin (r+2) → ℂ) (ξ : ℂ) :
    mean a b t (fun i => conj (p i)) (conj ξ) = conj (mean a b t p ξ) := by
  simp only [mean_eq_sum,map_add,map_mul,map_sub,map_one,conj_ofReal,map_sum,map_div₀,← exp_conj,
    complexColorLog,map_natCast]

theorem update_conj {r : ℕ} (a b : ℕ) (t : ℝ) (p : Fin (r+2) → ℂ) (y : ℂ) :
    update a b t ((fun i => conj (p i)),conj y) = conj (update a b t (p,y)) := by
  simp only [update,tilt_conj,mean_conj]

namespace Center

variable {r a b : ℕ} {t : ℝ} {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ}

theorem conjugate (C : Center a b t w ν ρ s₀ D T) {p : Fin (r+2) → ℂ}
    (hp : p ∈ actualDisk w ν ρ) :
    C.s (fun i => conj (p i)) = conj (C.s p) ∧ C.xi (fun i => conj (p i)) = conj (C.xi p) := by
  let p' (i : Fin (r+2)) := conj (p i)
  have hp' : p' ∈ actualDisk w ν ρ := by
    intro i
    have he : ‖p' i-(ν i:ℂ)‖ = ‖p i-(ν i:ℂ)‖ := by
      change ‖conj (p i)-(ν i:ℂ)‖ = _
      simpa only [map_sub,conj_ofReal] using norm_conj (p i-(ν i:ℂ))
    rw [he]
    exact hp i
  have hB : conj (C.s p) ∈ closedBall (s₀:ℂ) D := by
    rw [mem_closedBall_iff_norm]
    have h := mem_closedBall_iff_norm.mp (ball_subset_closedBall (C.s_mem p hp))
    simpa only [map_sub,conj_ofReal,norm_conj] using
      (show ‖conj (C.s p-(s₀:ℂ))‖ ≤ D by simpa only [norm_conj] using h)
  have hfix : update a b t (p,C.s p) = C.s p := by
    rw [update,← C.tilt_eq p hp,← C.count_eq p hp]
  have he := C.unique p' hp' (conj (C.s p)) hB (by
    change update a b t ((fun i => conj (p i)),conj (C.s p)) = _
    rw [update_conj,hfix])
  refine ⟨he.symm,?_⟩
  change C.xi p' = _
  rw [C.tilt_eq p' hp',← he,C.tilt_eq p hp,tilt_conj]

/-- Every real point of the actual disc has the real count root and its
associated real tilt. -/
theorem atRealPoint (C : Center a b t w ν ρ s₀ D T) {v : Fin (r+2) → ℝ}
    (hv : (fun i => (v i:ℂ)) ∈ actualDisk w ν ρ) :
    let p := fun i => (v i:ℂ)
    let y := (C.s p).re
    C.s p = (y:ℂ) ∧ C.xi p = (interpolatedCountTilt a b (v 0) t y:ℂ) ∧
      interpolatedCountMean a b (fun i => Real.exp (v i)) t
        (interpolatedCountTilt a b (v 0) t y) = y := by
  dsimp only
  have h := (C.conjugate hv).1
  simp only [conj_ofReal] at h
  have he := (conj_eq_iff_re.mp h.symm).symm
  have ht := C.tilt_eq _ hv
  rw [he,tilt_ofReal] at ht
  refine ⟨he,ht,?_⟩
  have hm := C.count_eq _ hv
  rw [ht,mean_ofReal] at hm
  exact (ofReal_inj.mp (he.symm.trans hm)).symm

end Center
end
end Foulkes.FixedScale.Transition.EmptyComplex
