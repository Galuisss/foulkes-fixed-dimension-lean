import Foulkes.Transition.EmptyLocal.MixedWeyl

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Real Filter Topology Equiv Spatial Spatial.Sample
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- Cut all orbit representatives at the same scaled radius. This keeps the
central domain invariant under the complete reference cluster. -/
def centralDomain (x : Sample r) (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) : Set (Phases r) :=
  {v | ∀ σ : G, ‖x.orbit false σ.val v‖ ≤ R}

theorem centralDomain_closed (x : Sample r) (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) :
    IsClosed (centralDomain x G R) := by
  unfold centralDomain
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun σ : G => isClosed_le (x.orbit_continuous false σ.val).norm continuous_const

private theorem orbit_mul (x : Sample r) (joint : Bool) (σ τ : Perm (Fin (r+2))) (v : Phases r) :
    x.orbit joint σ (x.orbit joint τ v) = x.orbit joint (σ*τ) v := by
  funext i
  rw [Sample.orbit,Sample.orbit_scale,Sample.orbit]
  have he (i : Fin (r+2)) : (σ*τ).symm i = τ.symm (σ.symm i) := rfl
  cases i using Fin.cases <;> simp [Function.comp_apply,Spatial.extend,he]

theorem centralDomain_orbit (x : Sample r) (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ)
    (σ : G) (v : Phases r) :
    x.orbit false σ.val v ∈ centralDomain x G R ↔ v ∈ centralDomain x G R := by
  have hForward (τ : G) {u : Phases r} (hu : u ∈ centralDomain x G R) :
      x.orbit false τ.val u ∈ centralDomain x G R := by
    intro ρ
    rw [orbit_mul]
    exact hu (ρ*τ)
  refine ⟨fun h => ?_,hForward σ⟩
  have hh := hForward σ⁻¹ h
  change x.orbit false σ.val.symm (x.orbit false σ.val v) ∈ centralDomain x G R at hh
  rwa [Sample.orbit_cancel] at hh

/-- Outside the invariant central domain, the original scaled angle has
crossed the radius divided by the common orbit bound. -/
theorem norm_gt_of_notMem_centralDomain (x : Sample r) (G : Subgroup (Perm (Fin (r+2))))
    {R C : ℝ} (hC : 0 < C) {v : Phases r}
    (hOrbit : ∀ σ : G, ‖x.orbit false σ.val v‖ ≤ C*‖v‖)
    (hv : v ∉ centralDomain x G R) : R/C < ‖v‖ := by
  by_contra! h
  apply hv
  intro σ
  exact (hOrbit σ).trans (by rw [mul_comm]; exact (le_div_iff₀ hC).mp h)

private theorem orbit_pureSpatial (x : Sample r) (σ : Perm (Fin (r+2))) (v : Phases r) :
    x.orbit false σ v = x.orbit true σ v := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    have he : (extend σ).symm i.succ = (σ.symm i).succ := rfl
    simp only [Sample.orbit,he,Spatial.Saddle.sizes,Fin.cons_succ,Spatial.Saddle.scale_eval]

theorem eventually_norm_gt_outside_centralDomain {s : ℕ → Sample r} {M : ℝ} (hr : Regime s M)
    (R : ℕ → ℝ) :
    ∀ᶠ t in atTop, ∀ v ∉ centralDomain (s t) (cluster s true) (R t),
      R t/orbitBound r M < ‖v‖ := by
  have hb := orbit_both (joint:=true) hr
  filter_upwards [hb] with t ht v hv
  refine norm_gt_of_notMem_centralDomain (s t) (cluster s true)
    (zero_lt_one.trans_le (orbitBound_ge _ _)) (fun σ => ?_) hv
  rw [orbit_pureSpatial]
  exact (ht σ v).1

theorem eventually_mem_centralDomain {s : ℕ → Sample r} {M : ℝ} (hr : Regime s M)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (v : Phases r) :
    ∀ᶠ t in atTop, v ∈ centralDomain (s t) (cluster s true) (R t) := by
  filter_upwards [orbit_both (joint:=true) hr, hR.eventually_ge_atTop (orbitBound r M*‖v‖)] with t hO hR
  intro σ
  rw [orbit_pureSpatial]
  exact (hO σ v).1.trans hR

end
end Foulkes.FixedScale.Transition.EmptyLocal
