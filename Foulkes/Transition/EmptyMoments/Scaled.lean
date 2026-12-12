import Foulkes.Transition.EmptyMoments.Reference

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Real Filter Topology Spatial EmptyCenter
open LargeBox (Phases)

noncomputable section
variable {r : ℕ}

private theorem phase_load_bound (x : Sample r) (V : Phases r) (i : Fin (r+2)) :
    x.w i * |x.phi false V i| ≤ √(2*volume x.z.v)*‖V‖ := by
  have hMass : x.z.mass i ≤ 2*volume x.z.v := by
    apply (x.z.mass_le i).trans
    unfold amount
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left x.z.volume_pos.le (exp_le_one_iff.mpr (x.z.neg i).le)) (by norm_num)
  have hEq : width x.z.v i * |x.phi false V i| = |V i.succ| / √(x.z.mass i) := by
    rw [← abs_of_nonneg (x.z.width_pos i).le,← abs_mul]
    change |width x.z.v i * Saddle.angle (x.z.scale false V) i| = _
    rw [x.z.angle_eval,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  have hs : 0 < √(x.z.mass i) := sqrt_pos.mpr (x.z.mass_pos i)
  have hMassEq : x.z.mass i*width x.z.v i = x.w i := by
    unfold Saddle.mass
    exact div_mul_cancel₀ _ (x.z.width_pos i).ne'
  calc
    _ = x.z.mass i*(width x.z.v i*|x.phi false V i|) := by rw [← mul_assoc,hMassEq]
    _ = √(x.z.mass i)*|V i.succ| := by
      rw [hEq,← mul_div_assoc,div_eq_iff hs.ne']
      have hsq := sq_sqrt (x.z.mass_pos i).le
      calc
        _ = (√(x.z.mass i))^2*|V i.succ| := by rw [hsq]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul (sqrt_le_sqrt hMass) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V i.succ)
      (abs_nonneg _) (sqrt_nonneg _)

def phaseLoadConstant (r : ℕ) (M : ℝ) : ℝ := (2:ℝ)^(r+6)*Saddle.lowerConstant r M*(r+2:ℝ)

theorem norm_phased_mean_le {q : Configuration r} (x : Sample r) (t : ℝ) (s ξ : ℂ)
    (p : Fin (r+2) → ℂ) (V : Phases r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {M δ : ℝ} (hδ : 0 < δ) (hLarge : 2^(r+3) < x.w 0) (hTilt : -M ≤ x.u)
    (hp : ∀ i, (p i).re ≤ inflate x.z.v i) (hξ : exp ξ.re ≤ 2)
    (ha : ∀ a : PositiveAlphabet r q.a, ‖Complex.exp ξ*positiveWeight (radii p) a‖ ≤ 1-δ)
    (hb : ∀ a : PositiveAlphabet r q.b, ‖Complex.exp ξ*positiveWeight (radii p) a‖ ≤ 1-δ)
    (hs : mean q t ξ p = s) :
    ‖mean q t ξ (move p (x.phi false V))-s‖ ≤
      phaseLoadConstant r M * (√(2*volume x.z.v)*‖V‖) / δ^2 := by
  let U (i : Fin (r+2)) := ((2:ℝ)^(r+5)*Saddle.lowerConstant r M)*x.w i
  let D := (2:ℝ)^(r+5)*Saddle.lowerConstant r M
  have hD : 0 ≤ D := mul_nonneg (by positivity) (Saddle.lowerConstant_pos _ _).le
  have h₁ := norm_mean_move_sub_le q t p ξ s (x.phi false V) ht ht' hδ hs ha hb U
    (colorCoordinateSum_le_load x p ξ hLarge hTilt hp hξ) (colorCoordinateSum_le_load x p ξ hLarge hTilt hp hξ)
  have hΦ : ∑ i, |x.phi false V i| * U i ≤ (r+2:ℝ)*D*(√(2*volume x.z.v)*‖V‖) := by
    calc
      _ ≤ ∑ _ : Fin (r+2), D*(√(2*volume x.z.v)*‖V‖) := by
        refine sum_le_sum fun i _ ↦ ?_
        have he : |x.phi false V i| * U i = D*(x.w i*|x.phi false V i|) := by
          unfold U D
          ring
        rw [he]
        exact mul_le_mul_of_nonneg_left (phase_load_bound x V i) hD
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,nsmul_eq_mul,mul_assoc]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hΦ (by positivity)).trans_eq ?_)
  unfold phaseLoadConstant D
  ring

theorem norm_phased_diskVariance_le {q : Configuration r} (x : Sample r) (t : ℝ)
    (p : Fin (r+2) → ℂ) (ξ : ℂ) (V : Phases r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {R δ : ℝ} (hδ : 0 < δ) (hp : ∀ i, (p i).re ≤ inflate x.z.v i) (hξR : exp (ξ.re+R) ≤ 2)
    (ha : ∀ a : PositiveAlphabet r q.a, ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp R ≤ 1-δ)
    (hb : ∀ a : PositiveAlphabet r q.b, ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp R ≤ 1-δ) :
    diskVariance q t (move p (x.phi false V)) ξ R ≤ (2:ℝ)^(r+3)*volume x.z.v/δ^2 := by
  rw [diskVariance_move]
  unfold diskVariance
  have hA := diskVariance_le_volume p ξ x.z.v hδ x.z.neg hp hξR ha
  have hB := diskVariance_le_volume p ξ x.z.v hδ x.z.neg hp hξR hb
  exact (add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hB ht)).trans_eq (by ring)

def countRadius (a ε : ℝ) : ℝ := a^(-(1/2+2*ε))

private theorem pow_small_of_radius {a ε δ : ℝ} (ha : 1 ≤ a) (hε : 0 ≤ ε)
    (hδ : a^(-ε/4) ≤ δ) :
    √a*a^ε/δ^2*countRadius a ε ≤ 1 ∧ a/δ^2*(countRadius a ε)^2 ≤ 1 := by
  have ha₀ := zero_lt_one.trans_le ha
  have hδ₀ := (rpow_pos_of_pos ha₀ _).trans_le hδ
  have hP : (δ⁻¹)^2 ≤ a^(ε/2) := by
    have he := inv_anti₀ (rpow_pos_of_pos ha₀ (-ε/4)) hδ
    have hf := pow_le_pow_left₀ (inv_nonneg.mpr hδ₀.le) he 2
    rw [← rpow_neg ha₀.le,← rpow_natCast (a^(-(-ε/4))) 2,← rpow_mul ha₀.le] at hf
    convert hf using 2
    ring
  have hp : 0 < countRadius a ε := rpow_pos_of_pos ha₀ _
  have h₁ : √a*a^ε/δ^2*countRadius a ε ≤ √a*a^ε*a^(ε/2)*countRadius a ε := by
    rw [div_eq_mul_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) hp.le
  have h₂ : a/δ^2*(countRadius a ε)^2 ≤ a*a^(ε/2)*(countRadius a ε)^2 := by
    rw [div_eq_mul_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP ha₀.le) (sq_nonneg _)
  constructor
  · refine h₁.trans ?_
    unfold countRadius
    rw [sqrt_eq_rpow,← rpow_add ha₀,← rpow_add ha₀,← rpow_add ha₀]
    exact rpow_le_one_of_one_le_of_nonpos ha (by linarith only [hε])
  · refine h₂.trans ?_
    unfold countRadius
    rw [← rpow_natCast (a^(-(1/2+2*ε))) 2,← rpow_mul ha₀.le]
    nth_rw 1 [← rpow_one a]
    rw [← rpow_add ha₀,← rpow_add ha₀]
    exact rpow_le_one_of_one_le_of_nonpos ha (by push_cast; linarith only [hε])

/-- The count disk of radius `a^(-1/2-2ε)` has a uniform centered
pressure bound on the reference phase window. -/
theorem countRadius_budget {q : Configuration r} (x : Sample r) (t : ℝ) (s ξ : ℂ)
    (p : Fin (r+2) → ℂ) (V : Phases r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {M C ε δ : ℝ} (hC : 0 < C) (hVol : volume x.z.v ≤ C*(q.a:ℝ)) (hε : 0 ≤ ε)
    (hV : ‖V‖ ≤ (q.a:ℝ)^ε) (hδ : (q.a:ℝ)^(-ε/4) ≤ δ)
    (hLarge : 2^(r+3) < x.w 0) (hTilt : -M ≤ x.u) (hp : ∀ i, (p i).re ≤ inflate x.z.v i)
    (hξ : exp (ξ.re+countRadius q.a ε) ≤ 2)
    (ha : ∀ a : PositiveAlphabet r q.a, ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp (countRadius q.a ε) ≤ 1-δ)
    (hb : ∀ a : PositiveAlphabet r q.b, ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp (countRadius q.a ε) ≤ 1-δ)
    (hs : mean q t ξ p = s) :
    let R := countRadius q.a ε
    ‖mean q t ξ (move p (x.phi false V))-s‖*R + diskVariance q t (move p (x.phi false V)) ξ R*R^2 ≤
      phaseLoadConstant r M*√(2*C)+(2:ℝ)^(r+3)*C := by
  intro R
  have hn : 1 ≤ (q.a:ℝ) := by exact_mod_cast (show 1 ≤ q.a from (by have := q.a_ge_two; omega))
  have hδ₀ := (rpow_pos_of_pos q.a_pos _).trans_le hδ
  have hR : 0 < R := rpow_pos_of_pos q.a_pos _
  have hx := (exp_le_exp.mpr (le_add_of_nonneg_right hR.le)).trans hξ
  have hPole {d : ℕ} (h : ∀ a : PositiveAlphabet r d, ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp R ≤ 1-δ)
      (a : PositiveAlphabet r d) : ‖Complex.exp ξ*positiveWeight (radii p) a‖ ≤ 1-δ :=
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr hR.le)).trans (h a)
  have hFirst := norm_phased_mean_le x t s ξ p V ht ht' hδ₀ hLarge hTilt hp hx (hPole ha) (hPole hb) hs
  have hSecond := norm_phased_diskVariance_le x t p ξ V ht ht' hδ₀ hp hξ ha hb
  have hs' : √(2*volume x.z.v) ≤ √(2*C)*√(q.a:ℝ) := (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hVol (by norm_num))).trans_eq (by rw [← mul_assoc,sqrt_mul (by positivity)])
  have hF : 0 ≤ phaseLoadConstant r M := by unfold phaseLoadConstant; have := Saddle.lowerConstant_pos r M; positivity
  obtain ⟨hK,hL⟩ := pow_small_of_radius hn hε hδ
  have h₁ : ‖mean q t ξ (move p (x.phi false V))-s‖*R ≤ phaseLoadConstant r M*√(2*C) := by
    have hh := hFirst.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hs' hV (norm_nonneg _) (by positivity)) hF) (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_right hh hR.le).trans ?_
    exact (show phaseLoadConstant r M*(√(2*C)*√(q.a:ℝ)*(q.a:ℝ)^ε)/δ^2*R =
      (phaseLoadConstant r M*√(2*C))*(√(q.a:ℝ)*(q.a:ℝ)^ε/δ^2*R) by ring).trans_le
      (mul_le_of_le_one_right (by positivity) hK)
  have h₂ : diskVariance q t (move p (x.phi false V)) ξ R*R^2 ≤ (2:ℝ)^(r+3)*C := by
    have hh := hSecond.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVol (by positivity)) (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
    exact (show (2:ℝ)^(r+3)*(C*(q.a:ℝ))/δ^2*R^2 = ((2:ℝ)^(r+3)*C)*((q.a:ℝ)/δ^2*R^2) by ring).trans_le
      (mul_le_of_le_one_right (by positivity) hL)
  exact add_le_add h₁ h₂

end
end Foulkes.FixedScale.Transition.EmptyMoments
