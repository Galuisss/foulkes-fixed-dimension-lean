import Foulkes.Transition.EmptyCenter.Split

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Real Spatial Spatial.Saddle ActiveShell Walls
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r b : ℕ}

private theorem tilt_le_distance (x : Sample r) {e : ℝ} (he : 0 ≤ e) {ξ : ℂ}
    (hξ : ∀ i : Fin (r+1), ‖ξ‖ ≤ e*slack x.z.v i.succ) (α : Atom (r+2) b) :
    ‖tilt ξ (part α)‖ ≤ e*distance x.z.v α := by
  unfold tilt
  split_ifs with hh
  · obtain ⟨i,hi⟩ := hh
    have h := coordinate_le x.z.neg α i.succ
    have hp : 1 ≤ (part α i.succ:ℝ) := by exact_mod_cast hi
    have hs := le_mul_of_one_le_left (slack_pos x.z.neg i.succ).le hp
    exact (hξ i).trans (mul_le_mul_of_nonneg_left (hs.trans h) he)
  rw [norm_zero]
  exact mul_nonneg he (distance_nonneg x.z.neg α)

private theorem tilt_increment_le (x : Sample r) {e : ℝ} (he : 0 ≤ e)
    {ξ : ℂ} (hξ : ∀ i : Fin (r+1), ‖ξ‖ ≤ e*slack x.z.v i.succ)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk x.z.v (slack x.z.v) e) (α : Atom (r+2) b) :
    ‖tilt ξ (part α)+increment x.z.v p α‖ ≤ (2*e)*distance x.z.v α :=
  (norm_add_le _ _).trans ((add_le_add (tilt_le_distance x he hξ α)
    (increment_bound hp α)).trans_eq (by ring))

private theorem letterLog_re_le (x : Sample r) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8)
    {ξ : ℂ} (hξ : ∀ i : Fin (r+1), ‖ξ‖ ≤ e*slack x.z.v i.succ)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk x.z.v (slack x.z.v) e) (α : Atom (r+2) b) :
    (tilt ξ (part α)+occupation α p).re ≤ logAt α 0 (inflate x.z.v)-distance x.z.v α/4 := by
  rw [occupation_eq_increment α x.z.v,← add_assoc,add_comm (tilt ξ (part α)),
    add_assoc,Complex.add_re,Complex.ofReal_re,log_inflate]
  have hd := distance_nonneg x.z.neg α
  have h := (Complex.re_le_norm _).trans (tilt_increment_le x he hξ hp α)
  linarith only [h,mul_le_mul_of_nonneg_right he' hd]

theorem commonCenter_error (x : Sample r) (hu : x.u = 0) (hw : 2^(r+3) < x.w 0)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8) {ξ : ℂ}
    (hξ : ∀ i : Fin (r+1), ‖ξ‖ ≤ e*slack x.z.v i.succ)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk x.z.v (slack x.z.v) e) (V : Phases r) :
    ‖(∑ α ∈ parts (r+2) x.d 2, letterCenter ξ p (x.phi false V) (part α))-x.z.localLog false V‖ ≤
      16*e*spectralCost r 0*((r+3:ℝ)*‖V‖^2) := by
  let φ := x.phi false V
  let S := parts (r+2) x.d 2
  rw [referenceCenter_eq x hu,← sum_sub_distrib]
  have hs := norm_sum_le S (fun α => letterCenter ξ p φ (part α) -
    letterCenter 0 (base x.z.v) φ (part α))
  refine hs.trans ((sum_le_sum (g:=fun α => 8*(2*e)*
    (binaryCurvature (logAt α 0 (inflate x.z.v))*(phaseValue α φ)^2)) (fun α hα => ?_)).trans ?_)
  · have h := atom_shift_le α x.z.v p x.z.neg (nonsingleton _ _ _ hα)
      (mul_nonneg (by norm_num) he) (by linarith only [he']) (tilt_increment_le x he hξ hp α) φ
    rw [← log_inflate] at h
    simpa only [letterCenter_atom,tilt,ite_self,zero_add,mul_assoc] using h
  · rw [← mul_sum]
    have ht := x.log_cost (M:=0) false V hw (by simp [hu])
    have hQ : (∑ α ∈ S, binaryCurvature (logAt α 0 (inflate x.z.v))*(phaseValue α φ)^2) =
        x.z.quadratic (inflate x.z.v) (x.psi false V) φ := by
      simp only [S,Saddle.quadratic,Box.pressureQuadratic,pad_logAt,phaseValue,hu]
      rfl
    rw [hQ]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)

private theorem scaled_covariance (x : Sample r) (hw : 2^(r+3) < x.w 0) (hu : x.u = 0)
    (V : Phases r) (S : Finset (Atom (r+2) b)) (hS : NonemptyParts S) :
    ∑ α ∈ S, binaryCurvature (logAt α 0 (inflate x.z.v))*(phaseValue α (x.phi false V))^2 ≤
      ((r+3:ℝ)^2*(4*(momentCost (r+2))^2*lowerConstant r 0))*‖V‖^2 := by
  let v := x.z.v
  let φ := x.phi false V
  let K := 4*(momentCost (r+2))^2*lowerConstant r 0
  let f (α : Atom (r+2) b) := binaryCurvature (logAt α 0 (inflate v))
  let w (i : Fin (r+2)) := (width v i*φ i)^2
  have hK : 0 ≤ K := by have := lowerConstant_pos r 0; unfold K; positivity
  have ha (α) (hα : α ∈ S) : 0 ≤ f α :=
    (curvature_pos (logAt_neg le_rfl (inflate_neg x.z.neg) (hS α hα))).le
  have hb (α : Atom (r+2) b) (hα : α ∈ S) :
      f α*(phaseValue α φ)^2 ≤ (r+3:ℝ)*∑ i,(f α*coordinate v α i^2)*w i := by
    have h := Saddle.affine_square v 0 φ α x.z.neg
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at h
    refine (mul_le_mul_of_nonneg_left h (ha α hα)).trans_eq ?_
    rw [mul_left_comm,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by dsimp [w]; ring
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum,sum_comm]
  simp_rw [← sum_mul]
  have hc (i : Fin (r+2)) : ∑ α ∈ S, f α*coordinate v α i^2 ≤ K*x.z.mass i := by
    refine (coordinate_covariance hS (u:=0) le_rfl x.z.neg i (fun _ => le_rfl)).trans ?_
    have h0 := x.z.amount_le (M:=0) hw (by simp [hu]) i
    unfold K
    rw [← mul_assoc 4]
    exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by ring)
  have hd := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (width v i*φ i)))
  simp_rw [mul_assoc,← mul_sum] at hd
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  have hdiag : (∑ i, x.z.mass i*w i) ≤ (r+3:ℝ)*‖V‖^2 := by
    have he := x.z.diagonal_scale false V
    change x.z.diagonal (x.psi false V) φ ≤ _ at he
    change (x.z.variance*0^2 + ∑ i, x.z.mass i*w i) ≤ _ at he
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] at he
    refine he.trans ?_
    have hf (i : Fin (r+3)) : (V i)^2 ≤ ‖V‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V i) _
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] using
      sum_le_sum (s:=univ) (fun i _ => hf i)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiag hK)
    (by positivity)).trans_eq (by unfold K; ring)

def shellVarianceConstant (r : ℕ) :=
  (r+3:ℝ)^2*(4*(momentCost (r+2))^2*lowerConstant r 0)

theorem shellCenter_bound (x : Sample r) (hu : x.u = 0) (hw : 2^(r+3) < x.w 0)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8) {ξ : ℂ}
    (hξ : ∀ i : Fin (r+1), ‖ξ‖ ≤ e*slack x.z.v i.succ)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk x.z.v (slack x.z.v) e) (V : Phases r) :
    ‖∑ α ∈ added (r+2) x.d b, letterCenter ξ p (x.phi false V) (part α)‖ ≤
      exp (-(x.d:ℝ)*slack x.z.v 0/4)*shellVarianceConstant r*‖V‖^2 := by
  let u := -(x.d:ℝ)*slack x.z.v 0/4
  let S := added (r+2) x.d b
  let φ := x.phi false V
  have hS : NonemptyParts S := by
    intro α hα
    have h := (mem_added α).mp hα
    unfold degree at h
    omega
  have hD (α : Atom (r+2) b) (hα : α ∈ S) : (x.d:ℝ)*slack x.z.v 0 ≤ distance x.z.v α := by
    have h := (mem_added α).mp hα
    have h' : (x.d:ℝ) ≤ ∑ i,(part α i:ℝ) := by exact_mod_cast h.le
    calc
      _ ≤ (∑ i,(part α i:ℝ))*slack x.z.v 0 :=
        mul_le_mul_of_nonneg_right h' (slack_pos x.z.neg 0).le
      _ ≤ _ := by
        rw [sum_mul,distance]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (x.slack_mono (Fin.zero_le i)) (Nat.cast_nonneg _)
  have hu₀ : u ≤ 0 := by
    unfold u
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) (slack_pos x.z.neg _).le) (by norm_num)
  have hp₀ (α : Atom (r+2) b) (hα : α ∈ S) : logAt α 0 (inflate x.z.v) < 0 :=
    logAt_neg le_rfl (inflate_neg x.z.neg) (hS α hα)
  have hcurv (α : Atom (r+2) b) (hα : α ∈ S) :
      binaryCurvature (logAt α 0 (inflate x.z.v)+u) ≤
        exp u*binaryCurvature (logAt α 0 (inflate x.z.v)) := by
    have hd := sub_pos.mpr (exp_lt_one_iff.mpr (hp₀ α hα))
    unfold binaryCurvature
    rw [exp_add,mul_comm (exp (logAt α 0 (inflate x.z.v))) (exp u),mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos u).le
    apply div_le_div_of_nonneg_left (exp_pos _).le (sq_pos_of_pos hd)
    exact pow_le_pow_left₀ hd.le (sub_le_sub_left (mul_le_of_le_one_left (exp_pos _).le
      (exp_le_one_iff.mpr hu₀)) _) _
  have hb (α : Atom (r+2) b) (hα : α ∈ S) :
      ‖letterCenter ξ p φ (part α)‖ ≤
        exp u * (binaryCurvature (logAt α 0 (inflate x.z.v))*(phaseValue α φ)^2) := by
    have hl := letterLog_re_le x he he' hξ hp α
    have hle : (tilt ξ (part α)+occupation α p).re ≤ logAt α 0 (inflate x.z.v)+u := by
      unfold u
      linarith only [hl,hD α hα]
    rw [letterCenter_atom]
    exact (norm_centered_realPhase_le (add_neg_of_neg_of_nonpos (hp₀ α hα) hu₀) hle _).trans
      ((mul_le_mul_of_nonneg_right (hcurv α hα) (sq_nonneg _)).trans_eq (by ring))
  refine (norm_sum_le S _).trans ((sum_le_sum hb).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (scaled_covariance x hw hu V S hS) (exp_pos u).le).trans_eq
    (by unfold shellVarianceConstant; ring)

end
end Foulkes.FixedScale.Transition.EmptyCenter
