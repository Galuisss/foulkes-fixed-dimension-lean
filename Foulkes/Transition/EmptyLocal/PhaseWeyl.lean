import Foulkes.Transition.EmptyLocal.Chamber

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Spatial Spatial.Sample Walls
open LargeBox (Phases)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section

variable {r : ℕ}

def phaseCost : ℝ := 2+12*exp 1

theorem phaseCost_pos : 0 < phaseCost := by unfold phaseCost; positivity

def span (ν b : Fin (r+2) → ℝ) (i j : Fin (r+2)) : ℝ := exp (ν i)*b j

private theorem span_pos (ν : Fin (r+2) → ℝ) {b : Fin (r+2) → ℝ}
    (hb : ∀ i, 0 < b i) (i j : Fin (r+2)) : 0 < span ν b i j :=
  mul_pos (exp_pos _) (hb _)

private theorem disk_exp {ν b : Fin (r+2) → ℝ} (hb : ∀ i, b i ≤ 1)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk ν b 1) (i : Fin (r+2)) :
    ‖Complex.exp (p i)‖ ≤ exp 1*exp (ν i) := by
  have hh := (Complex.re_le_norm _).trans (hp i)
  rw [Complex.sub_re,Complex.ofReal_re,one_mul] at hh
  rw [Complex.norm_exp,← exp_add,exp_le_exp]
  linarith only [hh,hb i]

private theorem leg_moveAt {ν b φ χ : Fin (r+2) → ℝ} (hb : ∀ i, b i ≤ 1)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk ν b 1) {ε : ℝ} {i : Fin (r+2)}
    (hφ : |φ i-χ i| ≤ ε*b i) :
    ‖leg φ p i-leg χ p i‖ ≤ 2*exp 1*ε*span ν b i i := by
  have ht := LargeBox.exp_error (norm_chord (φ i)).le (norm_chord (χ i)).le
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,norm_eq_abs,mul_one] at ht
  rw [leg,leg,← mul_sub,norm_mul]
  refine (mul_le_mul (disk_exp hb hp i) (ht.trans (mul_le_mul_of_nonneg_left hφ (by norm_num)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold span
  ring

theorem leg_boundAt {ν b φ : Fin (r+2) → ℝ} (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i ≤ 1)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk ν b 1) {H : ℝ}
    (hH : 1 ≤ H) (hφ : ∀ i, |φ i| ≤ 2*H*b i) (i : Fin (r+2)) :
    ‖leg φ p i-(exp (ν i):ℂ)‖ ≤ 6*exp 1*H*span ν b i i := by
  have hu := leg_moveAt hb₁ hp (i:=i) (φ:=φ) (χ:=0) (ε:=2*H) (by simpa only [Pi.zero_apply,sub_zero] using hφ i)
  simp only [leg,Pi.zero_apply,chord_zero,mul_one] at hu
  have ht : ‖Complex.exp (p i)-(exp (ν i):ℂ)‖ ≤ 2*exp 1*span ν b i i := by
    rw [Complex.ofReal_exp]
    have he : ‖Complex.exp (ν i:ℂ)‖ ≤ exp 1*exp (ν i) := by
      rw [Complex.norm_exp,Complex.ofReal_re]
      exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp_iff.mpr zero_le_one)
    refine (LargeBox.exp_error (disk_exp hb₁ hp i) he).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp i) (by norm_num))
      (by positivity)).trans_eq ?_
    unfold span
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (p i)) _).trans ?_
  unfold leg
  linarith only [hu,ht,mul_le_mul_of_nonneg_right hH (mul_pos (exp_pos 1) (span_pos ν hb i i)).le]

private def unitEdge (ν b φ : Fin (r+2) → ℝ) (p : Fin (r+2) → ℂ)
    (e : Fin (r+2) × Fin (r+2)) : ℂ :=
  (leg φ p e.1 - leg φ p e.2)/(span ν b e.1 e.2:ℂ)

private theorem unitEdge_bound {ν b φ : Fin (r+2) → ℝ}
    (hν : StrictAnti ν) (hn : ∀ i, ν i < 0)
    (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i ≤ 1) (hbmono : Monotone b)
    (hSlack : ∀ i, slack ν i ≤ 2*b i)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk ν b 1) {H : ℝ}
    (hH : 1 ≤ H) (hφ : ∀ i, |φ i| ≤ 2*H*b i) (e) (he : e ∈ edges r true) :
    ‖unitEdge ν b φ p e‖ ≤ phaseCost*H := by
  obtain ⟨i,j⟩ := e
  have hij : i < j := (edge_mem.mp he).1
  change ‖(leg φ p i-leg φ p j)/(span ν b i j:ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos (span_pos ν hb i j),
    div_le_iff₀ (span_pos ν hb i j),phaseCost]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (exp (ν i):ℂ) _).trans ?_
  have hh := norm_sub_le_norm_sub_add_norm_sub (exp (ν i):ℂ) (exp (ν j):ℂ) (leg φ p j)
  rw [← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,abs_of_pos (sub_pos.mpr (exp_lt_exp.mpr (hν hij))),
    norm_sub_rev (exp (ν j):ℂ) (leg φ p j)] at hh
  have hK := mul_nonneg (exp_pos 1).le (zero_le_one.trans hH)
  have hspan₁ : span ν b i i ≤ span ν b i j :=
    mul_le_mul_of_nonneg_left (hbmono hij.le) (exp_pos _).le
  have hspan₂ : span ν b j j ≤ span ν b i j :=
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hν hij).le) (hb j).le
  have hg : exp (ν i)-exp (ν j) ≤ 2*span ν b i j := by
    have ht := mul_le_mul_of_nonneg_left (hSlack j) (exp_pos (ν i)).le
    have he := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (hn i).le) (exp_pos (ν j)).le
    unfold span slack at *
    linarith only [ht,he]
  linarith only [hh,hg,leg_boundAt hb hb₁ hp hH hφ i,leg_boundAt hb hb₁ hp hH hφ j,
    mul_le_mul_of_nonneg_left hspan₁ hK,mul_le_mul_of_nonneg_left hspan₂ hK,
    mul_le_mul_of_nonneg_right hH (span_pos ν hb i j).le]

private theorem unitEdge_moveAt {ν b φ χ : Fin (r+2) → ℝ}
    (hν : StrictAnti ν) (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i ≤ 1) (hbmono : Monotone b)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk ν b 1) {H ε : ℝ}
    (hH : 1 ≤ H) (hε : 0 ≤ ε) (hm : ∀ i, |φ i-χ i| ≤ ε*H*b i) (e) (he : e ∈ edges r true) :
    ‖unitEdge ν b φ p e - unitEdge ν b χ p e‖ ≤ ε*(phaseCost*H) := by
  have hij := (edge_mem.mp he).1
  rw [unitEdge,unitEdge,← sub_div,sub_sub_sub_comm,norm_div,Complex.norm_real,norm_eq_abs,
    abs_of_pos (span_pos ν hb _ _),div_le_iff₀ (span_pos ν hb _ _),phaseCost]
  refine (norm_sub_le _ _).trans ?_
  have ht := mul_nonneg (exp_pos 1).le (mul_nonneg hε (zero_le_one.trans hH))
  have hs := (span_pos ν hb e.1 e.2).le
  have hspan₁ : span ν b e.1 e.1 ≤ span ν b e.1 e.2 :=
    mul_le_mul_of_nonneg_left (hbmono hij.le) (exp_pos _).le
  have hspan₂ : span ν b e.2 e.2 ≤ span ν b e.1 e.2 :=
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hν hij).le) (hb e.2).le
  linarith only [leg_moveAt hb₁ hp (hm e.1),leg_moveAt hb₁ hp (hm e.2),
    mul_le_mul_of_nonneg_left hspan₁ ht,mul_le_mul_of_nonneg_left hspan₂ ht,
    mul_nonneg ht hs,mul_nonneg (mul_nonneg hε (zero_le_one.trans hH)) hs]

private theorem unitEdge_prod (ν b φ : Fin (r+2) → ℝ) (p : Fin (r+2) → ℂ) :
    ∏ e ∈ edges r true, unitEdge ν b φ p e =
      inversionWeyl true (leg φ p) / (spanAt ν b:ℂ) := by
  simp only [unitEdge,spanAt,span,Complex.ofReal_prod,prod_div_distrib,edges_prod]

/-- Full Weyl products on the mixed-saddle disk have a fixed polynomial envelope. -/
theorem norm_weyl_leg_le {ν b φ : Fin (r+2) → ℝ} (hν : StrictAnti ν) (hn : ∀ i, ν i < 0)
    (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i ≤ 1) (hbmono : Monotone b)
    (hSlack : ∀ i, slack ν i ≤ 2*b i)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk ν b 1) {H : ℝ}
    (hH : 1 ≤ H) (hφ : ∀ i, |φ i| ≤ 2*H*b i) :
    ‖inversionWeyl true (leg φ p)‖ ≤ (phaseCost*H)^wallDegree r * spanAt ν b := by
  have hspan : 0 < spanAt ν b := prod_pos fun _ _ => span_pos ν hb _ _
  have h := prod_le_prod₀ (s:=edges r true) (fun e _ => norm_nonneg (unitEdge ν b φ p e))
    (unitEdge_bound hν hn hb hb₁ hbmono hSlack hp hH hφ)
  rwa [← norm_prod,unitEdge_prod,norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos hspan,
    div_le_iff₀ hspan,prod_const] at h

/-- Replacing the growing Weyl angles by zero costs one factor of the
growing-row step size before division by the walls. -/
theorem norm_weyl_kept_error_le (x : Sample r) {ν : Fin (r+2) → ℝ}
    (hν : StrictAnti ν) (hn : ∀ i, ν i < 0) (hSlack : ∀ i, slack ν i ≤ 2*slack x.z.v i)
    (B : Finset (Fin (r+2))) (v : Phases r) (hi : x.Inside (1+‖v‖^2) (x.phi false v))
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk ν (slack x.z.v) 1) :
    ‖inversionWeyl true (leg (x.phi false v) p) -
      inversionWeyl true (leg (kept B (x.phi false v)) p)‖ ≤
      (wallDegree r:ℝ)*x.stepsize B*(phaseCost*(1+‖v‖^2))^wallDegree r*spanAt ν (slack x.z.v) := by
  let b := slack x.z.v
  let φ := x.phi false v
  let ψ := kept B φ
  let H := 1+‖v‖^2
  have hH : 1 ≤ H := le_add_of_nonneg_right (sq_nonneg _)
  have hε := x.stepsize_nonneg B
  have hb : ∀ i, 0 < b i := slack_pos x.z.neg
  have hb₁ (i : Fin (r+2)) : b i ≤ 1 := sub_le_self _ (exp_pos _).le
  have hbmono : Monotone b := x.slack_mono
  have hm (i : Fin (r+2)) : |φ i-ψ i| ≤ x.stepsize B*H*b i := x.phase_move false v B i
  have h := prod_error (edges r true) (unitEdge ν b φ p) (unitEdge ν b ψ p)
    (mul_nonneg phaseCost_pos.le (zero_le_one.trans hH)) hε
    (unitEdge_bound hν hn hb hb₁ hbmono hSlack hp hH hi)
    (unitEdge_bound hν hn hb hb₁ hbmono hSlack hp hH (hi.kept B))
    (unitEdge_moveAt hν hb hb₁ hbmono hp hH hε hm)
  have hspan : 0 < spanAt ν b := prod_pos fun _ _ => span_pos ν hb _ _
  rwa [unitEdge_prod,unitEdge_prod,← sub_div,norm_div,Complex.norm_real,norm_eq_abs,
    abs_of_pos hspan,div_le_iff₀ hspan] at h

end
end Foulkes.FixedScale.Transition.EmptyLocal
