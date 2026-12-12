import Foulkes.Transition.Box.SaddleCountScale
import Foulkes.Transition.Box.CountOuter

namespace Foulkes.FixedScale.Spatial.Saddle

open Finset Real Filter Topology Transition.Box
open LargeBox (Phases)
noncomputable section

variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u)

def InAngleCube (joint : Bool) (X : Phases r) : Prop :=
  |countPhase joint (z.scale joint X)| ≤ π ∧ ∀ i, |angle (z.scale joint X) i| ≤ π

private def angleRate (r : ℕ) (M : ℝ) :=
  exp (-M+2*(2*log (exp (-1))-2*((r+2:ℝ)*(1+2))))/(4*2^(r+2)*Rectangle.phaseBound r)

private theorem angleRate_pos (r : ℕ) (M : ℝ) : 0 < angleRate r M := by
  have := Rectangle.phaseBound_pos (r:=r)
  unfold angleRate
  positivity

private theorem damping_eq (M : ℝ) : z.box.damping M 2 (exp (-1)) (2^(r+2)) = angleRate r M := by
  unfold Rectangle.damping Rectangle.floorMass Rectangle.baseExponent angleRate
  rfl

private def countRate (r : ℕ) (M : ℝ) :=
  min (1/8) (angleRate r M/(8*Rectangle.massConstant r (1/2) 1))

private theorem countRate_pos (r : ℕ) (M : ℝ) : 0 < countRate r M :=
  lt_min (by norm_num) (div_pos (angleRate_pos r M)
    (mul_pos (by norm_num) (Rectangle.massConstant_pos (by norm_num) zero_lt_one)))

theorem norm_localLog_exp (joint : Bool) (X : Phases r) :
    ‖Complex.exp (z.localLog joint X)‖ =
      ‖complexEuler (parts (r+2) d 2) u (pad z.v) (countPhase joint (z.scale joint X))
          (pad (angle (z.scale joint X)))‖ / realEuler (parts (r+2) d 2) u (pad z.v) := by
  have hp : 0 < realEuler (parts (r+2) d 2) u (pad z.v) :=
    prod_pos fun α hα => inv_pos.mpr (sub_pos.mpr (z.atom_lt α hα))
  rw [localLog,exp_centeredLog z.atom_lt,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Complex.norm_exp]
  simp [Complex.mul_re]

private theorem spacePhase_nonneg (ψ : ℝ) (φ : Fin (r+3) → ℝ) :
    0 ≤ z.box.phaseSize ψ φ z.sparsity :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (z.sparsity_pos i).le (sq_nonneg _))

private theorem local_angle (hw : 2^(r+3) < w 0) (hm : -M ≤ u) {joint : Bool}
    {X : Phases r} (hX : z.InAngleCube joint X) :
    ‖Complex.exp (z.localLog joint X)‖ ≤
      exp (-(angleRate r M*volume z.v*
        z.box.phaseSize (countPhase joint (z.scale joint X)) (pad (angle (z.scale joint X))) z.sparsity)) := by
  rw [z.norm_localLog_exp,← z.damping_eq]
  exact z.angle_bound hw hm _ _ hX.2 hX.1

private theorem joint_angle (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (hu : u < 0)
    (hroom : (4*log 2)*width z.v 0 ≤ (d:ℝ)) {X : Phases r} (hX : z.InAngleCube true X) :
    ‖Complex.exp (z.localLog true X)‖ ≤
      exp (-(countRate r M*z.variance*countPenalty (countPole u) (X 0/√z.variance))) := by
  have hs : z.box.volume ≤ volume z.v :=
    prod_le_prod₀ (fun i _ => Nat.cast_nonneg (z.box.width i)) (fun i _ => steps_le z.neg i)
  have hv : volume z.v ≤ 2^(r+2) * z.box.volume := by
    have hh := filled_size z.neg z.fits
    rw [Rectangle.card_grid,Nat.cast_prod] at hh
    exact hh
  have hd : 2*(log 2*width z.v 0/(1/2)) ≤ (d:ℝ) :=
    hroom.trans_eq' (by ring)
  have ha (i : Fin (r+2)) : (z.box.width i:ℝ) ≤ width z.v 0 :=
    (steps_le z.neg i).trans (width_anti z.neg (z.strict.antitone (Fin.zero_le i)))
  rw [z.norm_localLog_exp]
  have hh := z.box.colorbox_true_count (ψ:=countPhase true (z.scale true X))
    (φ:=pad (angle (z.scale true X))) (covers z.neg z.fits) (z.radii hw hm) z.upper_radii
    hu (by positivity) hv zero_lt_one (by simpa only [one_mul] using hs)
    (z.width_pos 0) ha hd (fun α hα => nonSingleton_partner hα
      (highAtoms_degree z.upper_radii (z.width_pos 0) ha hd α hα)) rfl hX.2 hX.1
  refine hh.trans (exp_le_exp.mpr (neg_le_neg ?_))
  rw [z.damping_eq,z.variance_eq]
  have hψ : countPhase true (z.scale true X) = X 0/√z.variance := by
    simp only [countPhase,ite_true,scale_eval,sizes,Fin.cons_zero,countSize]
  rw [hψ]
  have hp := z.spacePhase_nonneg 0 (pad (angle (z.scale true X)))
  have hv' := zero_lt_one.trans_le (volume_ge z.neg)
  exact le_add_of_nonneg_left (by have := angleRate_pos r M; positivity)

private theorem width_le_mass (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (i : Fin (r+2)) :
    width z.v i ≤ 1+lowerConstant r M*z.mass i := by
  have hwv : width z.v i ≤ volume z.v := by
    unfold volume
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact le_mul_of_one_le_right (z.width_pos i).le (one_le_prod₀ fun j _ => width_ge z.neg j)
  have he := (mul_le_mul_of_nonneg_left hwv (exp_pos (z.v i)).le).trans
    (z.amount_le hw hm i)
  change exp (z.v i)*width z.v i ≤ _ at he
  rw [width_div z.neg i] at he
  linarith only [he]

private theorem abs_of_angle (joint : Bool) (X : Phases r) (i : Fin (r+2)) :
    |X i.succ| = width z.v i * |angle (z.scale joint X) i| * √(z.mass i) := by
  have hx := congrArg abs (z.angle_eval joint X i)
  rw [abs_mul,abs_of_pos (z.width_pos i),abs_div,abs_of_pos (sqrt_pos.mpr (z.mass_pos i))] at hx
  exact ((eq_div_iff (sqrt_pos.mpr (z.mass_pos i)).ne').mp hx).symm

private theorem spatial_damping (hw : 2^(r+3) < w 0) (hm : -M ≤ u) {joint : Bool}
    {X : Phases r} (hX : z.InAngleCube joint X) (i : Fin (r+2)) :
    ‖Complex.exp (z.localLog joint X)‖ ≤
      exp (-(angleRate r M/8*min ((X i.succ)^2) (z.mass i))) := by
  let θ := angle (z.scale joint X)
  let s := (z.box.width i:ℝ)*|θ i|
  let m := z.mass i
  let V := volume z.v
  have hm' : 0 < m := z.mass_pos i
  have hv : 0 < V := zero_lt_one.trans_le (volume_ge z.neg)
  have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have ha : |X i.succ| ≤ 2*s*√m := by
    rw [z.abs_of_angle]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_steps z.neg i)
      (abs_nonneg (θ i))).trans_eq (by
        change 2*(steps z.v i:ℝ)*|θ i| = 2*((steps z.v i:ℝ)*|θ i|)
        ring)) (sqrt_nonneg _)
  have hb : (X i.succ)^2 ≤ 4*m*s^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt hm'.le] at hh
    exact hh.trans_eq (by ring)
  have he : min ((X i.succ)^2) m ≤ 4*m*(min 1 s)^2 := by
    by_cases h : s ≤ 1
    · rw [min_eq_right h]
      exact (min_le_left _ _).trans hb
    · rw [min_eq_left (le_of_not_ge h),one_pow,mul_one]
      linarith only [min_le_right ((X i.succ)^2) m,hm']
  have hc : m ≤ 2*(V*z.sparsity i) := (z.mass_le i).trans
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (z.radius_le i) hv.le).trans_eq'
      (by unfold V amount; ring)) (by norm_num))
  have hsize : z.sparsity i*(min 1 s)^2 ≤
      z.box.phaseSize (countPhase joint (z.scale joint X)) (pad θ) z.sparsity := by
    unfold Rectangle.phaseSize
    exact (single_le_sum (f:=fun j => z.sparsity j*
      (min 1 ((z.box.width j:ℝ)*|pad θ j.succ|))^2)
      (fun j _ => mul_nonneg (z.sparsity_pos j).le (sq_nonneg _)) (mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  refine (z.local_angle hw hm hX).trans (exp_le_exp.mpr (neg_le_neg ?_))
  have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (min 1 s))
  have h2 := mul_le_mul_of_nonneg_left hsize hv.le
  have h3 : min ((X i.succ)^2) m ≤ 8*(V*
      z.box.phaseSize (countPhase joint (z.scale joint X)) (pad θ) z.sparsity) := by
    linarith only [he,h1,h2]
  have hh := mul_le_mul_of_nonneg_left h3
    (div_nonneg (angleRate_pos r M).le (by norm_num : (0:ℝ) ≤ 8))
  exact hh.trans_eq (by ring)

private def spatialConstant (r : ℕ) (M : ℝ) := 1+π^2*(1+lowerConstant r M)^2

private theorem spatialConstant_pos : 0 < spatialConstant r M := by
  unfold spatialConstant
  positivity

private theorem spatial_poly (hw : 2^(r+3) < w 0) (hm : -M ≤ u) {joint : Bool}
    {X : Phases r} (hX : z.InAngleCube joint X) (i : Fin (r+2)) :
    1+(X i.succ)^2 ≤ spatialConstant r M*(1+min ((X i.succ)^2) (z.mass i))^3 := by
  let m := z.mass i
  let L := lowerConstant r M
  have hL : 0 ≤ L := by unfold L lowerConstant; positivity
  have hm' : 0 < m := z.mass_pos i
  have hD : 1 ≤ spatialConstant r M := le_add_of_nonneg_right (by positivity)
  by_cases ht : (X i.succ)^2 ≤ m
  · rw [min_eq_left ht]
    have hh := pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg (X i.succ)))
      (show (1:ℕ) ≤ 3 by decide)
    rw [pow_one] at hh
    exact hh.trans (le_mul_of_one_le_left (by positivity) hD)
  · rw [min_eq_right (le_of_not_ge ht)]
    have ha : |X i.succ| ≤ width z.v i*π*√m := by
      rw [z.abs_of_angle]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hX.2 i) (z.width_pos i).le)
        (sqrt_nonneg _)
    have hπ := pi_pos
    have hb : (X i.succ)^2 ≤ π^2*(width z.v i)^2*m := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [sq_abs,mul_pow,mul_pow,sq_sqrt hm'.le] at hh
      exact hh.trans_eq (by ring)
    have hw' : width z.v i ≤ (1+L)*(1+m) := (z.width_le_mass hw hm i).trans (by
      change 1+L*m ≤ _
      nlinarith only [hL,hm'])
    have hsq := pow_le_pow_left₀ (z.width_pos i).le hw' 2
    have he : π^2*(width z.v i)^2*m ≤ π^2*(1+L)^2*(1+m)^3 := by
      calc
        _ ≤ π^2*((1+L)*(1+m))^2*(1+m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
            (le_add_of_nonneg_left zero_le_one) hm'.le (by positivity)
        _ = _ := by ring
    have h1 := one_le_pow₀ (le_add_of_nonneg_right hm'.le) (n:=3)
    change 1+(X i.succ)^2 ≤ (1+π^2*(1+L)^2)*(1+m)^3
    linarith only [hb,he,h1]

private theorem exp_poly {a t D x : ℝ} {k N : ℕ} (ha : 0 < a) (ht : 0 ≤ t)
    (hD : 0 < D) (hx : 1+x^2 ≤ D*(1+t)^k) :
    exp (-(a*t)) ≤ (exp a*((k*N).factorial:ℝ)*D^N/a^(k*N)) / (1+x^2)^N := by
  have hval : 0 < a*(1+t) := by positivity
  have hfac : 0 < ((k*N).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hh := (div_le_iff₀ hfac).mp (pow_div_factorial_le_exp (a*(1+t)) hval.le (k*N))
  have hx' := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x^2) hx N
  rw [mul_pow,← pow_mul] at hx'
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hx' (exp_pos _).le).trans ?_
  have he : exp (-(a*t))*exp (a+a*t) = exp a := by rw [← exp_add]; congr 1; ring
  apply (le_div_iff₀ (pow_pos ha _)).2
  calc
    _ = (exp (-(a*t))*D^N)*(a*(1+t))^(k*N) := by rw [mul_pow]; ring
    _ ≤ (exp (-(a*t))*D^N)*(exp (a*(1+t))*((k*N).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [show a*(1+t) = a+a*t by ring,← he]; ring

private theorem count_poly {c t t₀ x : ℝ} {N : ℕ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hc : 0 ≤ c) (hN : (N:ℝ) ≤ c*t₀) :
    exp (-(c*t*log (1+x^2/(4*π^2*t)))) ≤ (max 1 (4*π^2*t₀))^N/(1+x^2)^N := by
  have hπ := pi_pos
  let B := 4*π^2*t₀
  have hB : 0 < B := by unfold B; positivity
  let X := 1+x^2/B
  have hX : 1 ≤ X := le_add_of_nonneg_right (by positivity)
  have hp : 0 < X := zero_lt_one.trans_le hX
  have hh : exp (-(c*t₀*log X)) ≤ (X^N)⁻¹ := by
    calc
      _ ≤ exp (-((N:ℝ)*log X)) := exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right hN (log_nonneg hX)))
      _ = _ := by rw [← log_pow,exp_neg,exp_log (pow_pos hp _)]
  refine (normalized_count_envelope ht₀ ht hc).trans (hh.trans ?_)
  rw [inv_eq_one_div,div_le_div_iff₀ (pow_pos hp _) (by positivity),one_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h₁ := le_max_left (1:ℝ) B
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) B) (by positivity : 0 ≤ x^2/B)
  have he : B*(x^2/B) = x^2 := mul_div_cancel₀ _ hB.ne'
  change 1+x^2 ≤ max 1 B*X
  calc
    _ = 1+B*(x^2/B) := by rw [he]
    _ ≤ max 1 B+max 1 B*(x^2/B) := add_le_add h₁ h₂
    _ = _ := by unfold X; ring

/-- Uniform polynomial domination on the scaled frequency cube.
The spatial-only integral has an independent Gaussian count coordinate. -/
theorem eventually_localLog_polynomial_envelope {D : ℕ → ℕ} {W : ℕ → Fin (r+2) → ℝ}
    {u : ℕ → ℝ} (z : ∀ n, Saddle (D n) (W n) (u n)) (joint : Bool) {M : ℝ}
    (hw : Tendsto (fun n => W n 0) atTop atTop)
    (hm : ∀ᶠ n in atTop, -M ≤ u n)
    (hroom : joint = true → ∀ᶠ n in atTop,
      u n < 0 ∧ (4*log 2)*width (z n).v 0 ≤ (D n:ℝ))
    (hV : joint = true → Tendsto (fun n => countPole (u n)*√(z n).variance) atTop atTop)
    (N : ℕ) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ X : Phases r, (z n).InAngleCube joint X →
      ‖Complex.exp ((z n).localLog joint X)‖ * (if joint then 1 else exp (-(X 0)^2)) ≤
        K*(1+‖X‖^2)^(-(N:ℝ)) := by
  let a := angleRate r M/8
  let c := countRate r M
  let t₀ := ((N:ℝ)+1)/c
  let Kspace := exp a*((3*N).factorial:ℝ)*(spatialConstant r M)^N/a^(3*N)
  let Kfree := exp 1*(N.factorial:ℝ)
  let Kcount := (max 1 (4*π^2*t₀))^N
  have ha : 0 < a := div_pos (angleRate_pos r M) (by norm_num)
  have hc : 0 < c := countRate_pos r M
  have ht₀ : 0 < t₀ := by unfold t₀; positivity
  have hKspace : 0 < Kspace := by unfold Kspace; have := spatialConstant_pos (r:=r) (M:=M); positivity
  have hKfree : 0 < Kfree := by unfold Kfree; positivity
  have hKcount : 0 < Kcount := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  refine ⟨Kspace+Kfree+Kcount, by positivity, ?_⟩
  have hroom' : ∀ᶠ n in atTop, joint = true →
      u n < 0 ∧ (4*log 2)*width (z n).v 0 ≤ (D n:ℝ) := by
    by_cases hj : joint = true
    · exact (hroom hj).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hactive : ∀ᶠ n in atTop, joint = true → t₀ ≤ (z n).variance*(countPole (u n))^2 := by
    by_cases hj : joint = true
    · filter_upwards [(hV hj).eventually_ge_atTop (√t₀)] with n hn _
      have h := pow_le_pow_left₀ (sqrt_nonneg _) hn 2
      rw [sq_sqrt ht₀.le,mul_pow,sq_sqrt (z n).variance_pos.le,mul_comm] at h
      exact h
    · exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [hw.eventually_gt_atTop (2^(r+3)),hm,hroom',hactive] with n hwn hmn hrn han
  intro X hX
  let F := ‖Complex.exp ((z n).localLog joint X)‖
  let J := if joint then 1 else exp (-(X 0)^2)
  let K := Kspace+Kfree+Kcount
  have hJ : J ≤ 1 := by
    unfold J
    split_ifs
    · rfl
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hF : F ≤ 1 := ((z n).local_angle hwn hmn hX).trans (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (angleRate_pos r M).le (zero_lt_one.trans_le (volume_ge (z n).neg)).le)
      ((z n).spacePhase_nonneg _ _))))
  have hcoord (i : Fin (r+3)) : F*J ≤ K/(1+(X i)^2)^N := by
    cases i using Fin.cases with
    | zero =>
      cases joint
      · change F*exp (-(X 0)^2) ≤ _
        have hfree := exp_poly (a:=1) (t:=(X 0)^2) (D:=1) (x:=X 0) (k:=1) (N:=N)
          zero_lt_one (sq_nonneg _) zero_lt_one (by simp)
        have hfree' : exp (-(X 0)^2) ≤ Kfree/(1+(X 0)^2)^N := by simpa [Kfree] using hfree
        exact (mul_le_of_le_one_left (exp_pos _).le hF).trans
          (hfree'.trans (div_le_div_of_nonneg_right (by unfold K; linarith only [hKspace,hKcount])
            (by positivity)))
      · change F*1 ≤ _
        rw [mul_one]
        have hNj : (N:ℝ) ≤ c*t₀ := by
          have he : c*t₀ = (N:ℝ)+1 := by unfold t₀; field_simp
          rw [he]
          exact le_add_of_nonneg_right zero_le_one
        have hh := (z n).joint_angle hwn hmn (hrn rfl).1 (hrn rfl).2 hX
        rw [mul_assoc,normalized_countPenalty (z n).variance_pos] at hh
        have hcountK : Kcount ≤ K := by unfold K; linarith only [hKspace,hKfree]
        have hb := (count_poly (x:=X 0) ht₀ (han rfl) hc.le hNj).trans
          (div_le_div_of_nonneg_right hcountK (by positivity : 0 ≤ (1+(X 0)^2)^N))
        exact hh.trans (by simpa only [c,mul_assoc] using hb)
    | succ i =>
      have ht : 0 ≤ min ((X i.succ)^2) ((z n).mass i) := le_min (sq_nonneg _) ((z n).mass_pos i).le
      have hh := exp_poly (N:=N) ha ht spatialConstant_pos ((z n).spatial_poly hwn hmn hX i)
      exact (mul_le_of_le_one_right (norm_nonneg _) hJ).trans
        (((z n).spatial_damping hwn hmn hX i).trans
          (hh.trans (div_le_div_of_nonneg_right (by unfold K; linarith only [hKfree,hKcount])
            (by positivity))))
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i : Fin (r+3) => |X i|) univ_nonempty
  have hnorm : ‖X‖ = |X i| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun j => by simpa only [Real.norm_eq_abs] using hi j (mem_univ _)))
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm X i)
  rw [rpow_neg (by positivity),rpow_natCast,← div_eq_mul_inv,hnorm,sq_abs]
  exact hcoord i

/-- Width control on the degree scale supplies room for the doubles used
in the joint frequency bound. -/
theorem eventually_localLog_polynomial_envelope_of_width {D : ℕ → ℕ}
    {W : ℕ → Fin (r+2) → ℝ} {u : ℕ → ℝ} (z : ∀ n, Saddle (D n) (W n) (u n))
    (joint : Bool) {M : ℝ} (hd : Tendsto D atTop atTop)
    (hw : Tendsto (fun n => W n 0) atTop atTop) (hm : ∀ᶠ n in atTop, -M ≤ u n)
    (hu : joint = true → ∀ᶠ n in atTop, u n < 0)
    (hwidth : Tendsto (fun n => width (z n).v 0 * log (D n:ℝ)/(D n:ℝ)) atTop (𝓝 0))
    (hV : joint = true → Tendsto (fun n => countPole (u n)*√(z n).variance) atTop atTop)
    (N : ℕ) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ X : Phases r, (z n).InAngleCube joint X →
      ‖Complex.exp ((z n).localLog joint X)‖ * (if joint then 1 else exp (-(X 0)^2)) ≤
        K*(1+‖X‖^2)^(-(N:ℝ)) := by
  have hr := eventually_headRoom z hd (headWidth_div_tendsto z hd hwidth) (4*log 2)
  exact eventually_localLog_polynomial_envelope z joint hw hm
    (fun hj => (hu hj).and hr) hV N

theorem integrable_polynomial_envelope (K : ℝ) {N : ℕ} (hN : r+3 < 2*N) :
    MeasureTheory.Integrable (fun X : Phases r => K*(1+‖X‖^2)^(-(N:ℝ))) := by
  have h : (Module.finrank ℝ (Phases r):ℝ) < 2*(N:ℝ) := by
    rw [Module.finrank_fin_fun]
    exact_mod_cast hN
  have hh := (integrable_rpow_neg_one_add_norm_sq
    (μ:=MeasureTheory.volume) h).const_mul K
  convert hh using 1
  funext X
  rw [show -(2*(N:ℝ))/2 = -(N:ℝ) by ring]

end
end Foulkes.FixedScale.Spatial.Saddle
