import Foulkes.Transition.CountProfile

namespace Foulkes.FixedScale.Transition

open Set Real

/-- An exact real mixed saddle with the count in its strict feasible interval. -/
structure EmptyCountStationary {r : ℕ} (x : Configuration r) (t J : ℝ)
    (L : Fin (r+2) → ℝ) where
  w : Fin (r+2) → ℝ
  s : ℝ
  neg : ∀ i, w i < 0
  count_mem : s ∈ Ioo (0:ℝ) J
  count_eq : s = interpolatedCountMean x.a x.b (fun k => exp (w k)) t
    (interpolatedCountTilt x.a x.b (w 0) t s)
  loads : ∀ i, mixedSpatialLoad x t s (interpolatedCountTilt x.a x.b (w 0) t s) w i = L i

namespace EmptyCountStationary

noncomputable def xi {r : ℕ} {x : Configuration r} {t J : ℝ} {L : Fin (r+2) → ℝ}
    (z : EmptyCountStationary x t J L) : ℝ := interpolatedCountTilt x.a x.b (z.w 0) t z.s

theorem xi_nonpos {r : ℕ} {x : Configuration r} {t J : ℝ} {L : Fin (r+2) → ℝ}
    (z : EmptyCountStationary x t J L) (ht : t ∈ Icc 0 1) (hJ : J ≤ x.a) : z.xi ≤ 0 := by
  have hs : z.s < (x.a:ℝ)+1 := by linarith only [z.count_mem.2,hJ]
  have hab : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
  exact interpolatedCountTilt_nonpos (z.neg 0) ht hs (by linarith only [hs,hab])

end EmptyCountStationary
end Foulkes.FixedScale.Transition
