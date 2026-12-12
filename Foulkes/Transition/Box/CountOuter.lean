import Foulkes.Transition.Box.CountPairs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
open scoped Classical
noncomputable section

variable {r d : ℕ}

theorem low_variance_le_radius {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1/2) :
    variance p ≤ 4*p := by
  unfold variance
  rw [show 4*p = p/(1/4) by ring]
  exact div_le_div_of_nonneg_left hp (by norm_num)
    ((by norm_num : (1:ℝ)/4=(1/2)^2).trans_le
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by linarith only [h]) 2))

theorem variance_le_high_add_mass (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ) :
    countVariance S u v ≤ highVariance (highAtoms S u v) u v+4*(∑ α ∈ S, atomRadius u v α) := by
  unfold countVariance highVariance highAtoms
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro α hα
  change variance (atomRadius u v α) ≤ _
  by_cases h : 1/2 ≤ atomRadius u v α
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right h,zero_add]
    exact low_variance_le_radius (exp_pos _).le (le_of_lt (lt_of_not_ge h))

theorem countPenalty_nonneg {δ ψ : ℝ} (hδ : 0 < δ) : 0 ≤ countPenalty δ ψ := by
  unfold countPenalty
  exact mul_nonneg (sq_nonneg _) (log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem countPenalty_le_sq {δ ψ : ℝ} (hδ : 0 < δ) : countPenalty δ ψ ≤ ψ^2 := by
  have hπ : 0 < π := pi_pos
  have hπ₁ : 1 ≤ 4*π^2 := by nlinarith only [pi_gt_three,sq_nonneg (π-3)]
  unfold countPenalty
  have h := log_le_sub_one_of_pos (show 0 < 1+ψ^2/(4*π^2*δ^2) by positivity)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg δ)).trans ?_
  calc
    _ = ψ^2/(4*π^2) := by field_simp; ring
    _ ≤ _ := div_le_self (sq_nonneg _) hπ₁

theorem log_one_add_ge_ratio {x : ℝ} (hx : 0 ≤ x) :
    x/(1+x) ≤ log (1+x) := by
  have hp : 0 < 1+x := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hh : (1+x)⁻¹ - 1 = -(x/(1+x)) := by field_simp; ring
  rw [hh] at h
  linarith only [h]

theorem countPenalty_small {δ ψ : ℝ} (hδ : 0 < δ) (hψ : |ψ| ≤ δ) :
    ψ^2/(8*π^2) ≤ countPenalty δ ψ := by
  let x := ψ^2/(4*π^2*δ^2)
  have hπ₁ : 1 ≤ 4*π^2 := by nlinarith only [pi_gt_three,sq_nonneg (π-3)]
  have hx : 0 ≤ x := by have := pi_pos; unfold x; positivity
  have hx₁ : x ≤ 1 := by
    have hψsq : ψ^2 ≤ δ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ψ) hψ 2
    unfold x
    rw [div_le_iff₀ (by have := pi_pos; positivity),one_mul]
    exact hψsq.trans (le_mul_of_one_le_left (sq_nonneg _) hπ₁)
  have hm : x/2 ≤ x/(1+x) :=
    div_le_div_of_nonneg_left hx (by positivity) (by linarith only [hx₁])
  have hl := mul_le_mul_of_nonneg_left (hm.trans (log_one_add_ge_ratio hx)) (sq_nonneg δ)
  unfold countPenalty
  refine hl.trans_eq' ?_
  unfold x
  field_simp
  ring

/-- Combine ordinary box damping and the high-variance doubling bound. -/
theorem count_outer_bound {S : Finset (Atom r d)} {u ψ R a M : ℝ}
    {v φ : Fin (r+3) → ℝ} {spatial : ℝ}
    (hu : u < 0) (ha : 0 < a) (hM : 0 < M)
    (hbox : ‖complexEuler S u v ψ φ‖/realEuler S u v ≤ exp (-(a*R*(ψ^2+spatial))))
    (hpairs : ‖complexEuler S u v ψ φ‖/realEuler S u v ≤
      exp (-(highVariance (highAtoms S u v) u v*countPenalty (countPole u) ψ)/4))
    (hMass : ∑ β ∈ S, atomRadius u v β ≤ M*R) :
    ‖complexEuler S u v ψ φ‖/realEuler S u v ≤
      exp (-(a*R*spatial/2 +
        min (1/8) (a/(8*M)) * countVariance S u v * countPenalty (countPole u) ψ)) := by
  let V := countVariance S u v
  let W := highVariance (highAtoms S u v) u v
  let P := countPenalty (countPole u) ψ
  let c := min (1/8) (a/(8*M))
  let h := a*R*(ψ^2+spatial)
  let g := W*P/4
  have hc : 0 ≤ c := (lt_min (by norm_num) (div_pos ha (by positivity))).le
  have hP : 0 ≤ P := countPenalty_nonneg (countPole_pos hu)
  have hp : P ≤ ψ^2 := countPenalty_le_sq (countPole_pos hu)
  have hW : 0 ≤ W := sum_nonneg fun _ _ => variance_nonneg (exp_pos _).le
  have hV : V ≤ W+4*(M*R) := (variance_le_high_add_mass _ _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMass (by norm_num)))
  have hR : 0 ≤ R := by
    have hh := (sum_nonneg (s:=S) fun β _ => (exp_pos (affineColorLog β u v)).le).trans hMass
    exact nonneg_of_mul_nonneg_right hh hM
  have h₁ : c*(W*P) ≤ (W*P)/8 := by
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg hW hP)).trans_eq (by ring)
  have h₂ : c*(4*(M*R)*P) ≤ a*R*ψ^2/2 := by
    calc
      _ ≤ (a/(8*M))*(4*(M*R)*P) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (a*R/2)*P := by field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
  have he : a*R*spatial/2+c*V*P ≤ (h+g)/2 := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hP) hc
    unfold h g
    linarith only [hh,h₁,h₂]
  refine le_trans ?_ (exp_le_exp.mpr (neg_le_neg he))
  rcases le_total h g with hh|hh
  · refine hpairs.trans (exp_le_exp.mpr ?_)
    have hg : -g ≤ -((h+g)/2) := by linarith only [hh]
    simpa only [g, W, P, neg_div] using hg
  · exact hbox.trans (exp_le_exp.mpr (by change -h ≤ -((h+g)/2); linarith only [hh]))

theorem normalized_countPenalty {V δ w : ℝ} (hV : 0 < V) :
    V*countPenalty δ (w/√V) = (V*δ^2)*log (1+w^2/(4*π^2*(V*δ^2))) := by
  unfold countPenalty
  rw [← mul_assoc,div_pow,sq_sqrt hV.le,div_div]
  rw [show V*(4*π^2*δ^2) = 4*π^2*(V*δ^2) by ring]

theorem normalized_count_envelope {t t₀ c w : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hc : 0 ≤ c) :
    exp (-(c*t*log (1+w^2/(4*π^2*t)))) ≤
      exp (-(c*t₀*log (1+w^2/(4*π^2*t₀)))) := by
  have hπ := pi_pos
  have ht' := ht₀.trans_le ht
  let a := w^2/(4*π^2*t₀)
  have ha : 0 ≤ a := by unfold a; positivity
  have h := log_concave_scale ha (div_nonneg ht₀.le ht'.le) ((div_le_one ht').mpr ht)
  apply exp_le_exp.mpr
  apply neg_le_neg
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ht'.le) hc
  have ht'': t*(t₀/t*log (1+a)) = t₀*log (1+a) := by field_simp
  have he : (t₀/t)*a = w^2/(4*π^2*t) := by unfold a; field_simp
  rw [ht'',he] at hh
  simpa only [a,mul_assoc] using hh

theorem count_envelope_integrable {t₀ : ℝ} (ht₀ : 0 < t₀) :
    MeasureTheory.Integrable (fun w : ℝ => (1+w^2/(4*π^2*t₀))⁻¹) := by
  have hπ := pi_pos
  let a := 4*π^2*t₀
  have ha : 0 < a := by unfold a; positivity
  have hh : 0 < √a := sqrt_pos.mpr ha
  convert integrable_inv_one_add_mul_sq (b:=(√a)⁻¹) (inv_ne_zero hh.ne') using 2 with w
  change (1+w^2/a)⁻¹ = _
  rw [inv_mul_eq_div,div_pow,sq_sqrt ha.le]

theorem normalized_count_integrable_envelope {t t₀ c w : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hc : 1 ≤ c*t₀) :
    exp (-(c*t*log (1+w^2/(4*π^2*t)))) ≤ (1+w^2/(4*π^2*t₀))⁻¹ := by
  have hπ := pi_pos
  have hc' : 0 ≤ c := nonneg_of_mul_nonneg_left (zero_le_one.trans hc) ht₀
  have hlog : 0 ≤ log (1+w^2/(4*π^2*t₀)) := log_nonneg
    (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ exp (-(c*t₀*log (1+w^2/(4*π^2*t₀)))) := normalized_count_envelope ht₀ ht hc'
    _ ≤ exp (-log (1+w^2/(4*π^2*t₀))) := exp_le_exp.mpr
      (neg_le_neg (le_mul_of_one_le_left hlog hc))
    _ = _ := by rw [exp_neg,exp_log (by positivity)]

namespace Rectangle

variable (B : Rectangle r d) {S : Finset (Atom r d)} {u ψ R T C κ c U A K K' : ℝ}
    {v φ : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

def massConstant (r : ℕ) (c K' : ℝ) := (1+2/c)^(r+2)*K'

theorem massConstant_pos (hc : 0 < c) (hK' : 0 < K') :
    0 < massConstant r c K' := by
  unfold massConstant
  positivity

/-- The same count scale controls the full contour once the high-radius
atoms and their doubles belong to the truncation. -/
theorem colorbox_true_count (hS : B.Coverage S) (hlo : B.Radii u v e T C κ)
    (hhi : B.UpperRadii u v e c U) (hu : u < 0)
    (hK : 0 < K) (hRK : R ≤ K*B.volume) (hK' : 0 < K') (hKR : B.volume ≤ K'*R)
    (hA : 0 < A) (hm : ∀ i, (B.width i:ℝ) ≤ A) (hd : 2*(log 2*A/c) ≤ d)
    (hdouble : ∀ α ∈ highAtoms S u v, countPartner α ∈ S)
    (hφ : φ 0 = 0) (hφπ : ∀ i : Fin (r+2), |φ i.succ| ≤ π) (hψ : |ψ| ≤ π) :
    ‖complexEuler S u v ψ φ‖/realEuler S u v ≤
      exp (-(B.damping T C κ K*R*B.phaseSize 0 φ e/2 +
        min (1/8) (B.damping T C κ K/(8*massConstant r c K')) *
          countVariance S u v*countPenalty (countPole u) ψ)) := by
  have hv (i : Fin (r+3)) : v i ≤ 0 := Fin.cases (by simp [hhi.gauge])
    (fun i => (hhi.spatial i).trans (neg_nonpos.mpr (div_nonneg hhi.decay.le
      (Nat.cast_nonneg _)))) i
  have hp (α : Atom r d) (_ : α ∈ S) : atomRadius u v α < 1 :=
    (atom_gap_ge_countPole hv α).trans_lt (by linarith only [countPole_pos hu])
  have hbox := B.colorbox hS hlo hK hRK hp hφ hφπ hψ
  have hphase : B.phaseSize ψ φ e = ψ^2+B.phaseSize 0 φ e := by simp [phaseSize]
  rw [hphase] at hbox
  exact count_outer_bound hu (B.damping_pos hK) (massConstant_pos (r:=r) hhi.decay hK') hbox
    (doubled_count_bound hu hhi.gauge hv hφ hψ (highAtoms_degree hhi hA hm hd) hdouble)
    ((B.mass_le (S:=S) hhi).trans ((mul_le_mul_of_nonneg_left hKR (by
      have := hhi.decay
      positivity)).trans_eq (by unfold massConstant; ring)))

end Rectangle

end
end Foulkes.FixedScale.Transition.Box
