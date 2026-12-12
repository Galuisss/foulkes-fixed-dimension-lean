import Foulkes.Transition.EmptyCenter.Comparison
import Foulkes.FixedScale.Spatial.LocalPositive

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Real Filter Topology Spatial Spatial.Sample Spatial.Saddle Walls Equiv
open LargeBox (Phases atomPhase)
open LargeBox.Saddle (chord)
open Diagonal
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- An actual-radius disk uses reference widths. Translation to the chamber
of the reference point costs the relative displacement of the real radii. -/
theorem actual_disk_subset {w ν : Fin (r+2) → ℝ} {e δ : ℝ}
    (hnear : ∀ i, |ν i-w i| ≤ e*slack w i) (σ : Perm (Fin (r+2))) :
    disk (ν ∘ σ) (slack w ∘ σ) δ ⊆ disk (w ∘ σ) (slack w ∘ σ) (δ+e) := by
  intro p hp i
  have hk := (norm_sub_le_norm_sub_add_norm_sub (p i) (ν (σ i):ℂ) (w (σ i):ℂ))
  have hh := hp i
  simp only [Function.comp_apply] at hh ⊢
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hk
  have hu := add_le_add hh (hnear (σ i))
  linarith only [hk,hu,add_mul δ e (slack w (σ i))]

theorem mixedCenter_orbit (x : Sample r) (q : Configuration r)
    (t : ℝ) (s ξ : ℂ) (σ : Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (p : Fin (r+2) → ℂ) (V : Phases r) :
    mixedCenter q t s ξ p (x.phi false V) =
      mixedCenter q t s ξ (p ∘ σ.symm) (x.phi false (x.orbit false σ V)) := by
  rw [x.orbit_phi]
  exact (mixedCenter_relabel q t s ξ σ.symm (σ.symm_apply_eq.mpr hσ.symm) p _).symm

theorem disk_at_orbit (x : Sample r) (σ : Perm (Fin (r+2))) {δ : ℝ}
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) δ) :
    p ∘ σ.symm ∈ disk x.z.v (slack x.z.v) δ :=
  x.orbit_disk σ hp

theorem norm_exp_le_of_log_error (z z₀ : ℂ) {E : ℝ} (h : ‖z-z₀‖ ≤ E) :
    ‖Complex.exp z‖ ≤ exp E*‖Complex.exp z₀‖ := by
  have hE := (Complex.re_le_norm (z-z₀)).trans h
  rw [Complex.sub_re] at hE
  rw [Complex.norm_exp,Complex.norm_exp,← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem norm_exp_sub_le_of_log_error (z z₀ : ℂ) {E : ℝ}
    (h : ‖z-z₀‖ ≤ E) (hE : E ≤ 1) :
    ‖Complex.exp z-Complex.exp z₀‖ ≤ (2*E)*‖Complex.exp z₀‖ := by
  rw [show Complex.exp z-Complex.exp z₀ = (Complex.exp (z-z₀)-1)*Complex.exp z₀ by
    rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((Complex.norm_exp_sub_one_le (h.trans hE)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))) (norm_nonneg _)

/-- On each retained arc the perturbed spatial centered exponential inherits
the reference envelope. The estimates also control its difference from the
reference exponential on chamber disks. -/
theorem center_orbit_envelope {s : ℕ → Sample r} {M : ℝ} (hr : Regime s M) (N : ℕ) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ V ∈ (s n).inversionDomain false,
      ∀ (σ : cluster s false) (Z : ℂ) (E : ℝ),
        ‖Z-(s n).z.localLog false ((s n).orbit false σ.val V)‖ ≤ E → E ≤ 1 →
          ‖Complex.exp Z‖*padding false V ≤ exp 1*(C/(1+‖V‖^2)^N) ∧
          ‖Complex.exp Z-Complex.exp ((s n).z.localLog false ((s n).orbit false σ.val V))‖ *
            padding false V ≤ (2*E)*(C/(1+‖V‖^2)^N) := by
  obtain ⟨K,hK,h⟩ := eventually_localLog_polynomial_envelope
    (fun n => (s n).z) false hr.large hr.tilt (fun h => Bool.noConfusion h)
    (fun h => Bool.noConfusion h) N
  let C := K*(orbitBound r M^2)^N
  have hC : 0 < C := by
    have := zero_lt_one.trans_le (orbitBound_ge r M)
    unfold C
    positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [h,orbit_both (joint:=false) hr] with n h hor V hV σ Z E hz hE
  let x := s n
  let z₀ := x.z.localLog false (x.orbit false σ.val V)
  have hl : ‖Complex.exp z₀‖*padding false V ≤ C/(1+‖V‖^2)^N :=
    x.envelope_pullback false σ.val V hK (orbitBound_ge r M) (hor σ V).2 N
      (h _ (x.domain_cube false _ ((x.orbit_mem false σ.val V).mpr hV)))
  have hE₀ : 0 ≤ E := (norm_nonneg _).trans hz
  refine ⟨?_,?_⟩
  · have he := (norm_exp_le_of_log_error Z z₀ hz).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hE) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right he (padding_pos _ _).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (exp_pos _).le)
  · exact (mul_le_mul_of_nonneg_right (norm_exp_sub_le_of_log_error Z z₀ hz hE)
      (padding_pos _ _).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (by positivity))


theorem mixedAmplitude_limit {s : ℕ → Sample r} {M : ℝ}
    {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    (h : Profile s B L) (hr : Regime s M) (hc : CountWindow s false)
    (Z : ℕ → Phases r → ℂ) (q : Phases r → ℝ)
    (hq : ∀ V, Tendsto (fun n => (s n).z.halfForm false V) atTop (𝓝 (q V)))
    (V : Phases r) (hZ : Tendsto (fun n => Z n V-(s n).z.localLog false V) atTop (𝓝 0)) :
    Tendsto (fun n => Complex.exp (Z n V)*chord ((s n).inversionPhase false V))
      atTop (𝓝 ((exp (-q (Spatial.cut B V)):ℂ)*
        ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) V i))) := by
  have hz := hZ.cexp
  rw [Complex.exp_zero] at hz
  have hh := hz.mul (h.exponential_limit hr hc V (hq (Spatial.cut B V)))
  rw [one_mul] at hh
  refine hh.congr fun n => ?_
  rw [← mul_assoc,← Complex.exp_add,sub_add_cancel]


end
end Foulkes.FixedScale.Transition.EmptyCenter
