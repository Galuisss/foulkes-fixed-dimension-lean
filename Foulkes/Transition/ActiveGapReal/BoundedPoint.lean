import Foulkes.Transition.ActiveGapReal.BoundedCounts
import Foulkes.Transition.ActiveGapReal.Shell
import Foulkes.Transition.ActiveReal.Geometry
import Foulkes.Transition.Box.Prefactor

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Spatial
noncomputable section

variable {r d : ℕ} {u : ℝ} {v : Fin (r+2) → ℝ}

theorem color_width_le (i : Fin (r+1)) (hv : v 0 < 0)
    (hc : v i.succ ≤ 2*v 0) : (1-exp (v i.succ-v 0))⁻¹ ≤ 2*width v i.succ := by
  have hneg : v i.succ < 0 := by linarith only [hv,hc]
  have hh := exp_le_exp.mpr (show v i.succ-v 0 ≤ v i.succ/2 by linarith only [hc])
  have hp : 0 < 1-exp (v i.succ/2) := sub_pos.mpr (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos hneg (by norm_num)))
  refine (inv_anti₀ hp (sub_le_sub_left hh 1)).trans ?_
  have he : exp (v i.succ) = exp (v i.succ/2)^2 := by
    rw [← exp_nat_mul]; congr 1; norm_num; ring
  have hlow : (1-exp (v i.succ))/2 ≤ 1-exp (v i.succ/2) := by
    rw [he]
    nlinarith only [sq_nonneg (1-exp (v i.succ/2))]
  have hg := sub_pos.mpr (exp_lt_one_iff.mpr hneg)
  exact (inv_anti₀ (div_pos hg (by norm_num)) hlow).trans_eq (by rw [inv_div,width]; rfl)

theorem log_colorFactor (hv : v 0 < 0) (hc : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0) :
    log (colorFactor v) = ∑ i : Fin (r+1), binaryPotential (v i.succ-v 0) := by
  unfold colorFactor
  rw [log_prod (fun i _ => inv_ne_zero (sub_pos.mpr
    (exp_lt_one_iff.mpr (by linarith only [hv,hc i]))).ne')]
  simp only [log_inv,binaryPotential]

theorem shifted_color_pressure_le (hv : ∀ i,v i < 0)
    (hc : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0) {W : ℝ}
    (hW : ∀ i : Fin (r+1), width v i.succ ≤ W) :
    log (colorFactor v) ≤ (∑ i : Fin (r+1), binaryPotential (v i.succ)) +
      (r+1:ℝ)*(2*W*(-v 0)) := by
  rw [log_colorFactor (hv 0) hc]
  have hterm (i : Fin (r+1)) :
      binaryPotential (v i.succ-v 0) ≤ binaryPotential (v i.succ)+2*W*(-v 0) := by
    have hne : v i.succ-v 0 < 0 := by linarith only [hv 0,hc i]
    have h := binaryPotential_support hne (hv i.succ)
    have hpos := sub_pos.mpr (exp_lt_one_iff.mpr hne)
    have hd : binaryDensity (v i.succ-v 0) ≤ 2*W :=
      (mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) (exp_le_one_iff.mpr hne.le)).trans
        ((color_width_le i (hv 0) (hc i)).trans (mul_le_mul_of_nonneg_left (hW i) (by norm_num)))
    linarith only [h,mul_le_mul_of_nonneg_right hd (neg_nonneg.mpr (hv 0).le)]
  exact (sum_le_sum (s:=univ) (fun i _ => hterm i)).trans_eq
    (by rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one])

/-- Quantitative separation between the color factor of one added
shell and the positive-color count at the saddle. -/
theorem bounded_color_surplus (hu : u ≤ 0) (hv : ∀ i,v i < 0)
    (hc : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0) {W κ p : ℝ}
    (hW : ∀ i : Fin (r+1), width v i.succ ≤ W)
    (hp : 0 ≤ p) (hcolor : p ≤ exp (v ((0:Fin (r+1)).succ))) (hcount : 1/2 ≤ exp u)
    (hsmall : exp (((d-1:ℕ):ℝ)*v 0) ≤ 1/2)
    (herr : κ+(r+1:ℝ)*W*(-u-3*v 0)+2*(r+2:ℝ)*exp (((d-1:ℕ):ℝ)*v 0) ≤ p^2/2) :
    log (colorFactor v)+κ ≤ (-v 0)*ActiveReal.positiveMean d u v := by
  have h₁ := shifted_color_pressure_le hv hc hW
  have h₂ := positiveMean_color_surplus hu hv hW hp hcolor hcount hsmall
  linarith only [h₁,h₂,herr]

private theorem positive_atom_radius_le {α : Spatial.Atom (r+2) d}
    (hu : u ≤ 0) (hv : ∀ i,v i < 0) (hα : α ∈ ActiveReal.positiveParts r d) :
    ∃ i : Fin (r+1), exp (logAt α u v) ≤ exp (v i.succ) := by
  obtain ⟨i,hi⟩ := (mem_filter.mp hα).2
  refine ⟨i,exp_le_exp.mpr ?_⟩
  have hP : (1:ℝ) ≤ part α i.succ := by exact_mod_cast hi
  have hs : (∑ j, (part α j:ℝ)*v j) ≤ (part α i.succ:ℝ)*v i.succ := by
    rw [← sum_erase_add univ _ (mem_univ i.succ)]
    exact add_le_of_nonpos_left (sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv j).le)
  unfold logAt
  linarith only [hs,hu,mul_le_mul_of_nonpos_right hP (hv i.succ).le]

theorem positiveMean_le_volume (hu : u ≤ 0) (hv : ∀ i,v i < 0) {W : ℝ}
    (hW : ∀ i : Fin (r+1), width v i.succ ≤ W) :
    ActiveReal.positiveMean d u v ≤ W*volume v := by
  have hW₀ : 0 ≤ W := (zero_le_one.trans (width_ge hv (0:Fin (r+1)).succ)).trans (hW 0)
  let S := ActiveReal.positiveParts r d
  have hterm (α) (hα : α ∈ S) : binaryDensity (logAt α u v) ≤ W*exp (logAt α u v) := by
    obtain ⟨i,hi⟩ := positive_atom_radius_le hu hv hα
    have hpos : 0 < 1-exp (v i.succ) := sub_pos.mpr (exp_lt_one_iff.mpr (hv i.succ))
    have hd : (1-exp (logAt α u v))⁻¹ ≤ W :=
      (inv_anti₀ hpos (sub_le_sub_left hi 1)).trans (hW i)
    unfold binaryDensity
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right hd (exp_pos _).le
  have hh := sum_le_sum (s:=S) hterm
  rw [← mul_sum] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ((ActiveReal.exp_sum_le S u hv).trans ?_) hW₀)
  exact mul_le_of_le_one_left (zero_le_one.trans (volume_ge hv)) (exp_le_one_iff.mpr hu)

theorem head_inverse_bounds {A C : ℝ} (hv : ∀ i,v i < 0) (hA : 0 < A) (hC : 0 < C)
    (hlo : A ≤ C*(width v 0-1)) (hhi : width v 0 ≤ C*A) :
    1/(C*A) ≤ -v 0 ∧ -v 0 ≤ C/A := by
  have ht : 0 < -v 0 := neg_pos.mpr (hv 0)
  constructor
  · apply (div_le_iff₀ (mul_pos hC hA)).2
    exact (width_lower hv 0).trans (mul_le_mul_of_nonneg_left hhi ht.le)
  · apply (le_div_iff₀ hA).2
    have hh := mul_le_mul_of_nonneg_left hlo ht.le
    have he := mul_le_mul_of_nonneg_left (width_upper hv 0) hC.le
    linarith only [hh,he]

/-- In the bounded-color case the count tilt is exponentially small
in the horizon, uniformly for all counts at least a. -/
theorem bounded_countPole_upper {q : Configuration r} {n d : ℕ} {x : Sample r}
    (hx : ActiveReal.Centered q n d x) (ha : q.a ≤ n) (hd : 2 ≤ d)
    {C W : ℝ} (hC : 0 < C) (hA : 0 < q.aScale)
    (hlo : q.aScale ≤ C*(width x.z.v 0-1)) (hhi : width x.z.v 0 ≤ C*q.aScale)
    (hV : volume x.z.v ≤ C*q.scale) (hW : ∀ i : Fin (r+1), width x.z.v i.succ ≤ W) :
    1-exp x.u ≤ exp (C^2*W*colorScale q-q.hScale/C) := by
  let τ := -x.z.v 0
  let s := ActiveReal.axisMean d x.u (x.z.v 0)
  let p := ActiveReal.positiveMean d x.u x.z.v
  have hτ : 0 < τ := neg_pos.mpr (x.z.neg 0)
  have hW₀ : 0 ≤ W := (zero_le_one.trans (width_ge x.z.neg (0:Fin (r+1)).succ)).trans (hW 0)
  have hpm : 0 ≤ p := ActiveReal.positiveMean_nonneg x.z.count x.z.neg
  have hP : p ≤ W*(C*q.scale) := (positiveMean_le_volume x.z.count x.z.neg hW).trans
    (mul_le_mul_of_nonneg_left hV hW₀)
  have hm := ActiveReal.mean_eq_positive_add_axis d x.u x.z.v
  have hn : mean (parts (r+2) d 2) x.u x.z.v = (n:ℝ) := by
    have h' := hx.mean
    change mean (parts (r+2) x.d 2) x.u x.z.v = _ at h'
    exact (congrArg (fun e : ℕ => mean (parts (r+2) e 2) x.u x.z.v) hx.degree).symm.trans h'
  rw [hn] at hm
  have hl := ActiveReal.axisMean_upper_log x.z.count (x.z.neg 0) hd
  have hD : 0 < 1-exp (x.u+(d:ℝ)*x.z.v 0) := by
    have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
    exact sub_pos.mpr (exp_lt_one_iff.mpr
      (add_neg_of_nonpos_of_neg x.z.count (mul_neg_of_pos_of_neg hd' (x.z.neg 0))))
  have hlog : log (1-exp (x.u+x.z.v 0)) ≤ -(τ*s) := by
    change τ*s ≤ _ at hl
    have h := log_nonpos hD.le (sub_le_self _ (exp_pos _).le)
    linarith only [h,hl]
  have hs := exp_le_exp.mpr hlog
  have hden : 0 < 1-exp (x.u+x.z.v 0) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (add_neg_of_nonpos_of_neg x.z.count (x.z.neg 0)))
  rw [exp_log hden] at hs
  have hδ : 1-exp x.u ≤ 1-exp (x.u+x.z.v 0) :=
    sub_le_sub_left (exp_le_exp.mpr (add_le_of_nonpos_right (x.z.neg 0).le)) _
  refine (hδ.trans hs).trans (exp_le_exp.mpr ?_)
  have hτb := head_inverse_bounds x.z.neg hA hC hlo hhi
  have ha' : (q.a:ℝ) ≤ n := Nat.cast_le.mpr ha
  have hL := mul_le_mul hτb.1 ha' q.a_pos.le hτ.le
  have hU := mul_le_mul hτb.2 hP hpm (div_nonneg hC.le hA.le)
  have h₁ : q.hScale/C ≤ τ*n := hL.trans_eq' (by unfold Configuration.hScale; ring)
  have h₂ : τ*p ≤ C^2*W*colorScale q := hU.trans_eq (by unfold colorScale; ring)
  change (n:ℝ) = p+s at hm
  rw [hm] at h₁
  linarith only [h₁,h₂]

end
end Foulkes.FixedScale.Transition.ActiveGapReal
