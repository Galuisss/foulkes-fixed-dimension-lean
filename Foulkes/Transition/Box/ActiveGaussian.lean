import Foulkes.Transition.Box.CountVariance

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real LargeBox Filter Topology
open scoped Classical
noncomputable section

namespace Rectangle
variable {r d : ℕ} (B : Rectangle r d) {S : Finset (Atom r d)} {u R L U : ℝ}
    {v : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

theorem countVariance_box_lower {T C κ K : ℝ}
    (hS : B.Coverage S) (hlo : B.Radii u v e T C κ)
    (hK : 0 < K) (hRK : R ≤ K*B.volume) (hp : ∀ α ∈ S, atomRadius u v α < 1) :
    (B.floorMass T C κ/K/phaseBound r)*R ≤ countVariance S u v := by
  have hh := B.count_spatial_hessian_lower (ψ:=1) (φ:=0) hS hlo hK hRK hp (by rfl)
  rw [pressureQuadratic_count] at hh
  simp only [diagonal,Pi.zero_apply,mul_zero,zero_pow (by decide : 2 ≠ 0),
    sum_const_zero,one_pow,add_zero,mul_one] at hh
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ phaseBound_pos).2 (hh.trans_eq (mul_comm _ _))

def activeQuadratic (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ)
    (R : ℝ) (e : Fin (r+2) → ℝ) (w : Phases r) : ℝ :=
  pressureQuadratic S u v (w 0/√(countVariance S u v)) (B.spatialPhase e R w)

theorem active_normalized_bounds (hV : 0 < countVariance S u v) (hR : 0 < R)
    (he : ∀ i, 0 < e i) (hL : 0 < L) (hU : 0 ≤ U)
    (hlo : ∀ ψ φ, φ 0 = 0 →
      L*(R*B.diagonal e ψ φ) ≤ pressureQuadratic S u v ψ φ)
    (hhi : ∀ φ, φ 0 = 0 → pressureQuadratic S u v 0 φ ≤ U*(R*B.diagonal e 0 φ))
    (w : Phases r) :
    (∑ i, (w i)^2) ≤ (2+(2*U+1)/L)*B.activeQuadratic S u v R e w ∧
      B.activeQuadratic S u v R e w ≤ (2*max 1 U)*∑ i, (w i)^2 := by
  let V := countVariance S u v
  let φ := B.spatialPhase e R w
  let ψ := w 0/√V
  have hφ : φ 0 = 0 := rfl
  have h := B.jointVariance_bounds hR.le (fun _ => (he _).le) hL hU (hlo ψ φ hφ) (hhi φ hφ)
  have heq : V*ψ^2+R*B.diagonal e 0 φ = ∑ i, (w i)^2 := by
    rw [← B.normalized_diagonal hR he w]
    unfold ψ φ
    have hv : 0 < V := hV
    simp only [diagonal,zero_pow (by decide : 2 ≠ 0),zero_add,div_pow,sq_sqrt hv.le,
      sq_sqrt hR.le,mul_div_cancel₀ _ hv.ne',mul_add,mul_div_cancel₀ _ hR.ne']
  rw [← heq]
  exact h

theorem active_cubic_control {δ C : ℝ} (hV : 0 < countVariance S u v) (hR : 0 < R)
    (he : ∀ i, 0 < e i) (hδ : 0 < δ) (hp : ∀ α ∈ S, atomRadius u v α ≤ 1-δ)
    (h₃ : ∀ i, B.cumulant S u v (Pi.single i 3) binaryThird ≤ C*(R*e i))
    (w : Phases r) :
    ‖centeredLog S u v (w 0/√(countVariance S u v)) (B.spatialPhase e R w) +
      (B.activeQuadratic S u v R e w:ℂ)/2‖ ≤
      2*(r+3:ℝ)^3 * (2*|w 0|^3/(δ*√(countVariance S u v)) +
        ∑ i, C*|w i.succ|^3/√(R*e i)) := by
  let V := countVariance S u v
  let φ := B.spatialPhase e R w
  let ψ := w 0/√V
  have hφ : φ 0 = 0 := rfl
  have hp' : ∀ α ∈ S, atomRadius u v α < 1 := fun α hα =>
    (hp α hα).trans_lt (by linarith only [hδ])
  refine (B.gaussian_cubic_control (ψ:=ψ) hp' hφ).trans
    ((B.true_count_cubic_control (ψ:=ψ) hδ hp).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hf : (2/δ)*V*|ψ|^3 = 2*|w 0|^3/(δ*√V) := by
      have hvp : 0 < √V := sqrt_pos.mpr hV
      unfold ψ
      have hv : 0 < V := hV
      have hs : (√V)^3 = V*√V := by rw [pow_succ, sq_sqrt hv.le]
      rw [abs_div,abs_of_pos hvp,div_pow,hs]
      field_simp
    rw [hf]
    refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
    refine (mul_le_mul_of_nonneg_right (h₃ i) (by positivity)).trans_eq ?_
    have hi := sqrt_pos.mpr (mul_pos hR (he i))
    have hw : 0 < (B.width i:ℝ) := Nat.cast_pos.mpr (B.width_pos i)
    have hh : (B.width i:ℝ)*φ i.succ = w i.succ/√(R*e i) := by
      unfold φ spatialPhase
      rw [Fin.cons_succ]
      field_simp
    have hp : (√(R*e i))^3 = (R*e i)*√(R*e i) := by rw [pow_succ,sq_sqrt (mul_pos hR (he i)).le]
    rw [hh,abs_div,abs_of_pos hi,div_pow,hp]
    field_simp [(he i).ne']

theorem inverse_count_scale_vanish {V δ : ℕ → ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < V n ∧ 0 < δ n)
    (h : Tendsto (fun n => V n*(δ n)^2) atTop atTop) :
    Tendsto (fun n => (δ n*√(V n))⁻¹) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp h)
  refine ht.congr' ?_
  filter_upwards [hpos] with n hn
  change (√(V n*(δ n)^2))⁻¹ = _
  rw [sqrt_mul hn.1.le,sqrt_sq hn.2.le,mul_comm]

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
