import Foulkes.Transition.EmptyMoments.Shell
import Foulkes.Transition.EmptyMoments.Analytic

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Real Spatial EmptyCenter
open LargeBox (Phases)

noncomputable section
variable {r : ℕ}

/-- A real exponential bound for the positive-color atoms on the
whole count disk, with a fixed fraction of the short-coordinate slack. -/
theorem diskPole_of_short_coordinates (d : ℕ) (p : Fin (r+2) → ℂ) (ξ : ℂ)
    {R η : ℝ} (hp : ∀ i, (p i).re < 0) (hη : 0 < η)
    (hshort : ∀ i : Fin (r+1), exp (p i.succ).re ≤ 1-η)
    (hξ : exp (ξ.re+R) ≤ 1+η/2) :
    ∀ a : PositiveAlphabet r d, ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp R ≤ 1-η/2 := by
  intro a
  obtain ⟨i,hi⟩ := a.property
  have hweight : positiveWeight (fun j ↦ exp (p j).re) a ≤ exp (p i.succ).re := by
    rw [← exp_positiveSpatialLog]
    apply exp_le_exp.mpr
    rw [positiveSpatialLog_apply,← sum_erase_add _ _ (mem_univ i.succ)]
    have hRest : (∑ j ∈ univ.erase i.succ, (a.val.2.val j:ℝ)*(p j).re) ≤ 0 :=
      sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hp j).le
    have hi' : (1:ℝ) ≤ a.val.2.val i.succ := by exact_mod_cast hi
    have he := mul_le_mul_of_nonpos_right hi' (hp i.succ).le
    linarith only [hRest,he]
  rw [norm_atom_log_eq,mul_right_comm,← exp_add]
  refine (mul_le_mul hξ (hweight.trans (hshort i)) (prod_nonneg fun _ _ ↦ pow_nonneg (exp_pos _).le _)
    (by linarith only [hη])).trans ?_
  nlinarith only [sq_nonneg η]

/-- The real reference pole persists on the half-slack polydisc. -/
theorem diskPole_of_inflate (d : ℕ) (p : Fin (r+2) → ℂ) (ξ : ℂ) (v : Fin (r+2) → ℝ)
    {R : ℝ} (hv : ∀ i, v i < 0) (hsort : Antitone v) (hp : ∀ i, (p i).re ≤ inflate v i)
    (hξ : exp (ξ.re+R) ≤ 1+(1-exp (v (Fin.succ 0)))/4) :
    ∀ a : PositiveAlphabet r d, ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp R ≤
      1-(1-exp (v (Fin.succ 0)))/4 := by
  have hη : 0 < (1-exp (v (Fin.succ 0)))/2 := half_pos (sub_pos.mpr (exp_lt_one_iff.mpr (hv _)))
  have hshort (i : Fin (r+1)) : exp (p i.succ).re ≤ 1-(1-exp (v (Fin.succ 0)))/2 := by
    have h₁ := exp_le_exp.mpr (hp i.succ)
    have h₂ := slack_half (slack_le v i.succ)
    have h₃ := exp_le_exp.mpr (hsort (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)))
    change 1-exp (v i.succ) ≤ 2*(1-exp (inflate v i.succ)) at h₂
    linarith only [h₁,h₂,h₃]
  have hp' (i : Fin (r+2)) : (p i).re < 0 := (hp i).trans_lt (inflate_neg hv i)
  have h := diskPole_of_short_coordinates d p ξ hp' hη hshort (R:=R) (by linarith only [hξ])
  intro a
  exact (h a).trans_eq (by ring)

/-- Uniform data at one complex point and one spatial phase. -/
structure MomentWindow (q : Configuration r) (x : Sample r) (t : ℝ) (s ξ : ℂ)
    (p : Fin (r+2) → ℂ) (V : Phases r) (M C ε δ : ℝ) : Prop where
  t_nonneg : 0 ≤ t
  t_le_one : t ≤ 1
  volumeConst_pos : 0 < C
  volume : volume x.z.v ≤ C*(q.a:ℝ)
  epsilon : 0 ≤ ε
  phase : ‖V‖ ≤ (q.a:ℝ)^ε
  gap : (q.a:ℝ)^(-ε/4) ≤ δ
  large : 2^(r+3) < x.w 0
  tilt : -M ≤ x.u
  spatial : ∀ i, (p i).re ≤ inflate x.z.v i
  count : exp (ξ.re+countRadius q.a ε) ≤ 2
  left : ∀ a : PositiveAlphabet r q.a,
    ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp (countRadius q.a ε) ≤ 1-δ
  right : ∀ a : PositiveAlphabet r q.b,
    ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp (countRadius q.a ε) ≤ 1-δ
  stationary : mean q t ξ p = s

def momentConstant (r : ℕ) (M C : ℝ) : ℝ := exp (phaseLoadConstant r M*√(2*C)+(2:ℝ)^(r+3)*C)

namespace MomentWindow
variable {q : Configuration r} {x : Sample r} {t : ℝ} {s ξ : ℂ} {p : Fin (r+2) → ℂ} {V : Phases r}
    {M C ε δ : ℝ} (h : MomentWindow q x t s ξ p V M C ε δ)
include h

theorem admissible_left : diskAdmissible q.a (move p (x.phi false V)) ξ (countRadius q.a ε) := by
  rw [diskAdmissible_move_iff]
  exact fun a ↦ (h.left a).trans_lt (by linarith only [h.gap,rpow_pos_of_pos q.a_pos (-ε/4)])

theorem admissible_right : diskAdmissible q.b (move p (x.phi false V)) ξ (countRadius q.a ε) := by
  rw [diskAdmissible_move_iff]
  exact fun a ↦ (h.right a).trans_lt (by linarith only [h.gap,rpow_pos_of_pos q.a_pos (-ε/4)])

/-- All count moments retain the factorial Cauchy factor and cost at
most one inverse count-disk radius per derivative. -/
theorem norm_moment_mul_le (D : ℂ → ℂ) (D₀ : ℝ)
    (hD : DifferentiableOn ℂ D (Metric.closedBall 0 (countRadius q.a ε)))
    (hDb : ∀ w ∈ Metric.sphere (0:ℂ) (countRadius q.a ε), ‖D w‖ ≤ D₀) (k : ℕ) :
    ‖iteratedDeriv k (fun w ↦ Complex.exp (center q t s ξ (move p (x.phi false V)) w)*D w) 0‖ ≤
      (k.factorial:ℝ)*(momentConstant r M C*D₀)*((q.a:ℝ)^(1/2+2*ε))^k := by
  have hBudget := countRadius_budget x t s ξ p V h.t_nonneg h.t_le_one h.volumeConst_pos h.volume h.epsilon
    h.phase h.gap h.large h.tilt h.spatial h.count h.left h.right h.stationary
  have hR : 0 < countRadius q.a ε := rpow_pos_of_pos q.a_pos _
  have hM := norm_iteratedDeriv_cexp_center_mul_le q t s ξ (move p (x.phi false V)) h.t_nonneg h.t_le_one hR
    h.admissible_left h.admissible_right hBudget D hD hDb k
  refine hM.trans_eq ?_
  rw [← momentConstant, countRadius, rpow_neg q.a_pos.le, inv_pow, div_inv_eq_mul]

theorem norm_moment_le (k : ℕ) :
    ‖iteratedDeriv k (fun w ↦ Complex.exp (center q t s ξ (move p (x.phi false V)) w)) 0‖ ≤
      (k.factorial:ℝ)*momentConstant r M C*((q.a:ℝ)^(1/2+2*ε))^k := by
  simpa only [mul_one] using h.norm_moment_mul_le (fun _ ↦ 1) 1 (differentiableOn_const _)
    (fun _ _ ↦ norm_one.le) k

/-- Inserting the newly admitted shells retains the width-gap factor
in the same count window. -/
theorem norm_shell_moment_le {K B ν s₀ : ℝ} (hp : (p 0).re < 0)
    (hsep : ∀ i : Fin (r+1), (p i.succ).re < (p 0).re)
    (hSmall : exp (ξ.re+countRadius q.a ε)*exp (p 0).re^(q.a+1) ≤ 1/2)
    (hK : 1 ≤ K) (hpert : exp ((q.b:ℝ)*((p 0).re-ν)) ≤ K) (hν : ν < 0) (hs₀ : 0 ≤ s₀)
    (hB : (∏ i : Fin (r+1), (1-exp ((p i.succ).re-(p 0).re))⁻¹) ≤ B) (k : ℕ) :
    ‖iteratedDeriv k (fun w ↦ Complex.exp (center q t s ξ (move p (x.phi false V)) w)*
      shell q (ξ+w) (move p (x.phi false V))) 0‖ ≤
      (k.factorial:ℝ)*(momentConstant r M C*(3*K*B*insertionShellScale q ν s₀))*((q.a:ℝ)^(1/2+2*ε))^k := by
  let D (w : ℂ) := shell q (ξ+w) (move p (x.phi false V))
  have hD := shell_shift_differentiableOn q (move p (x.phi false V)) ξ (countRadius q.a ε)
    h.admissible_left h.admissible_right
  exact h.norm_moment_mul_le D _ hD (fun w hw ↦ norm_shell_shift_le q p (x.phi false V) ξ
    ((by simpa using hw : ‖w‖ = countRadius q.a ε).le) hp hsep h.count hSmall hK hpert hν hs₀ hB) k

end MomentWindow
end
end Foulkes.FixedScale.Transition.EmptyMoments
