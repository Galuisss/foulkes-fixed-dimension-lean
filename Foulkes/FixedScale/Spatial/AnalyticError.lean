import Foulkes.FixedScale.Spatial.OrbitCenter

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}
open Equiv Walls
namespace Sample
variable (x : Sample r) (joint : Bool) (σ : Perm (Fin (r+2))) (v : Phases r)

def analyticError (B : Finset (Fin (r+2))) (p : Fin (r+2) → ℂ) :=
  Complex.exp (x.logKernel joint v p) * (padding joint v:ℂ) * chord (x.inversionPhase joint v) *
    (inversionSingletons joint (leg (x.phi joint v) p) /
      Complex.ofReal (inversionSingletons joint x.inversionRadius)) *
    (inversionWeyl joint (leg (x.phi joint v) p) -
      inversionWeyl joint (leg (kept B (x.phi joint v)) p))

theorem error_holo (B : Finset (Fin (r+2))) {δ : ℝ} {p : Fin (r+2) → ℂ}
    (hδ : δ ≤ 1/4) (hp : p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) δ) :
    DifferentiableAt ℂ (x.analyticError joint v B) p := by
  have hw (φ : Fin (r+2) → ℝ) :
      DifferentiableAt ℂ (fun y => inversionWeyl joint (leg φ y)) p := by
    simp_rw [← edges_prod]
    unfold leg;fun_prop
  have hs : DifferentiableAt ℂ
      (fun y => inversionSingletons joint (leg (x.phi joint v) y)) p := by
    unfold inversionSingletons leg
    split <;> fun_prop
  unfold analyticError
  simp only [div_eq_mul_inv]
  exact ((((x.log_holo joint σ v hδ hp).cexp.mul_const _).mul_const _).mul
    (hs.mul_const _)).mul ((hw _).sub (hw _))

def cost (r : ℕ) (joint : Bool) (H K ε : ℝ) (N : ℕ) :=
  K/H^N*(legCost*H)^(r+2)*((edges r joint).card*ε*(legCost*H)^(edges r joint).card)

theorem cost_nonneg {H K ε : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) (hε : 0 ≤ ε) (N : ℕ) :
    0 ≤ cost r joint H K ε N := by
  have := zero_lt_one.trans_le legCost_ge
  unfold cost;positivity

theorem analyticError_bound (B : Finset (Fin (r+2))) {K : ℝ} {N : ℕ}
    (hK : 0 < K) (hφ : x.Inside (1+‖v‖^2) (x.phi joint v)) {p : Fin (r+2) → ℂ}
    (hp : p ∈ disk x.z.v (slack x.z.v) 1)
    (he : ‖Complex.exp (x.logKernel joint v p)‖ * padding joint v ≤ K/(1+‖v‖^2)^N) :
    ‖x.analyticError joint v B p‖ ≤
      cost r joint (1+‖v‖^2) K (x.stepsize B) N*x.reference joint := by
  have hH : 1 ≤ 1+‖v‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hs := x.singletons_bound joint hp hH hφ
  have hw := x.edge_error joint hp hH hφ (hφ.kept B) (x.stepsize_nonneg B) (x.phase_move joint v B)
  simp only [analyticError,norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos (padding_pos joint v),
    norm_chord,mul_one,norm_div,abs_of_pos (x.inversionSingletons_pos joint)]
  have hl := zero_lt_one.trans_le legCost_ge
  rw [cost,mul_assoc _ (_ * _ ^ (edges r joint).card) (x.reference joint)]
  exact mul_le_mul (mul_le_mul he ((div_le_iff₀ (x.inversionSingletons_pos _)).mpr hs)
    (div_nonneg (norm_nonneg _) (x.inversionSingletons_pos _).le) (by positivity)) hw
      (norm_nonneg _) (by positivity)

open Equiv in
def errorMean (B : Finset (Fin (r+2))) (G : Subgroup (Perm (Fin (r+2)))) : Phases r → ℂ :=
  (x.inversionDomain joint).indicator fun v =>
    alternating G (x.analyticError joint v B) (base x.z.v) /
      ((Fintype.card G:ℂ)*Complex.ofReal (inversionWeyl joint x.inversionRadius))

def orderLoss (r : ℕ) (joint : Bool) := (r+2)+2*(edges r joint).card

def errorCost (r : ℕ) (joint : Bool) (δ K : ℝ) :=
  K*legCost^(r+2)*((edges r joint).card*legCost^(edges r joint).card)*
    (2/radius r δ)^(edges r joint).card

theorem cost_cancel {H : ℝ} (hH : 0 < H) (δ K ε : ℝ) (N : ℕ) :
    cost r joint H K ε (orderLoss r joint + N)*(2/radius r (δ/H))^(edges r joint).card =
      ε*(errorCost r joint δ K/H^N) := by
  have he : 2/radius r (δ/H) = (2/radius r δ)*H := by
    simp only [radius,div_eq_mul_inv,mul_inv,inv_inv]; ring
  rw [he,cost,errorCost,orderLoss,two_mul,pow_add,pow_add,pow_add,mul_pow,mul_pow,mul_pow]
  field_simp
  simp only [pow_add];ring

end Sample

open Sample in
theorem error_envelope (h : Profile s B L) (hr : Regime s M) (hc : CountWindow s joint)
    (hd : HeadRoom s joint) (hs : OddsLimits s) (N : ℕ) :
    ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ v, ‖(s t).errorMean joint B (cluster s joint) v‖ ≤
      (s t).stepsize B * (C/(1+‖v‖^2)^N) := by
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ*budget r M ≤ 1 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (div_pos zero_lt_one (budget_pos r M)))).mono fun δ hδ =>
        (le_div_iff₀ (budget_pos r M)).mp hδ
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ',hb,hu⟩ := (hpos.and
    ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds
      (by norm_num : (0:ℝ)<1/4))).and (hh.and (hs.swaps joint)))).exists
  obtain ⟨K,hK,hk⟩ := orbit_envelope hr hc hd hδ hδ' hb (orderLoss r joint + N)
  have hC : 0 ≤ errorCost r joint δ K := by
    have := zero_lt_one.trans_le legCost_ge
    have := radius_pos r hδ
    unfold errorCost;positivity
  refine ⟨_,hC,?_⟩
  filter_upwards [hu,hk,disk_inclusion (s:=s) (joint:=joint) hδ hδ',h.inside hr joint]
    with t ht he hi hf v
  by_cases hv : v ∈ (s t).inversionDomain joint
  · rw [errorMean,Set.indicator_of_mem hv,← cost_cancel _ (by positivity)]
    have ha := div_le_self hδ.le (le_add_of_nonneg_right (sq_nonneg ‖v‖))
    refine (s t).wall_division _ (by positivity) (ha.trans (by linarith)) (fun i j hij hj hu' =>
      ht i j hij hj (hu'.trans ha)) _ (cost_nonneg _ (by positivity) hK.le
        ((s t).stepsize_nonneg B) _) ?_ ?_
    · exact fun σ p hp => (s t).error_holo joint σ.val v B (ha.trans hδ') hp
    exact fun σ p hp => (s t).analyticError_bound joint v B hK (hf v)
      (hi v σ hp) (he v hv σ p hp)
  rw [errorMean,Set.indicator_of_notMem hv,norm_zero]
  exact mul_nonneg ((s t).stepsize_nonneg _) (by positivity)

end
end Foulkes.FixedScale.Spatial
