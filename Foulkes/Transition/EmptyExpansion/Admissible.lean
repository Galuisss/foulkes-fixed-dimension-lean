import Foulkes.Transition.EmptyExpansion.Analytic
import Foulkes.Transition.EmptyExpansion.DiskGeometry

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Real Filter Topology Spatial EmptyCenter
open Finset
noncomputable section

variable {r : ℕ}

private theorem axisAdmissible_of_ball {q : Configuration r} {v s : ℂ} {ν₀ s₀ A : ℝ}
    (hν₀ : ν₀ < 0) (hA : 0 < A) (hg : 2*A ≤ (q.a:ℝ)-s₀)
    (hv : ‖v-(ν₀:ℂ)‖ ≤ -ν₀/4) (hs : ‖s-(s₀:ℂ)‖ ≤ A) : AxisAdmissible q v s := by
  have hRe := (Complex.re_le_norm (v-(ν₀:ℂ))).trans hv
  rw [Complex.sub_re,Complex.ofReal_re] at hRe
  apply AxisAdmissible.of_first (by linarith only [hRe,hν₀])
  have hv' : ‖v+((-ν₀:ℝ):ℂ)‖ ≤ -ν₀/4 := by simpa only [Complex.ofReal_neg,← sub_eq_add_neg] using hv
  have h := EmptyComplex.axisArgument_re_le (n:=q.a) 0 hv' hs le_rfl hA (by linarith only [hg])
  have hneg : -(-ν₀)/2*(A+1) < 0 := mul_neg_of_neg_of_pos (by linarith only [hν₀]) (by positivity)
  rw [show (q.a:ℂ)+1-s = (q.a:ℂ)-s+1 by ring]
  simpa only [Nat.cast_zero,add_zero] using h.trans_lt (by simpa only [Nat.cast_zero,add_zero] using hneg)

/-- Both axial arguments on a permuted disc stay admissible when the axial
phase uses at most an eighth of the real mixed log-radius. -/
theorem axisAdmissible_orbit {q : Configuration r} {w ν : Fin (r+2) → ℝ} {ρ s₀ : ℝ}
    (hw₀ : w 0 < 0) (hclose : |ν 0-w 0| ≤ Spatial.slack w 0/4) (hρ : ρ ≤ 1/16)
    (hA : 0 < q.aScale) (hg : 2*q.aScale ≤ (q.a:ℝ)-s₀)
    {p : Fin (r+2) → ℂ} (hp : p ∈ EmptyComplex.orbitDisk w ν ρ)
    {s : ℂ} (hs : ‖s-(s₀:ℂ)‖ ≤ q.aScale) (φ : Fin (r+2) → ℝ) (hφ : |φ 0| ≤ -ν 0/8) :
    AxisAdmissible q (p 0) s ∧ AxisAdmissible q (move p φ 0) s := by
  obtain ⟨σ,hσ,hp⟩ := hp
  have hσp := hp 0
  change ‖p 0-(ν (σ 0):ℂ)‖ < ρ*(1-exp (w (σ 0))) at hσp
  rw [hσ] at hσp
  change ‖p 0-(ν 0:ℂ)‖ < ρ*Spatial.slack w 0 at hσp
  have hSl := Spatial.slack_le w 0
  have hν : ν 0 < 0 := by linarith only [(le_abs_self _).trans hclose,hSl,hw₀]
  have hSl' : Spatial.slack w 0 ≤ 2*(-ν 0) := by
    linarith only [(le_abs_self _).trans hclose,hSl,hw₀]
  have hp' : ‖p 0-(ν 0:ℂ)‖ ≤ -ν 0/8 := by
    calc
      _ ≤ ρ*Spatial.slack w 0 := hσp.le
      _ ≤ (1/16)*Spatial.slack w 0 := mul_le_mul_of_nonneg_right hρ (sub_nonneg.mpr (exp_le_one_iff.mpr hw₀.le))
      _ ≤ _ := by linarith only [hSl']
  have hφ' : ‖phase φ 0‖ ≤ -ν 0/8 := by
    simpa only [phase,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using hφ
  have hm : ‖move p φ 0-(ν 0:ℂ)‖ ≤ -ν 0/4 := by
    rw [show move p φ 0-(ν 0:ℂ) = (p 0-(ν 0:ℂ))+phase φ 0 by unfold move; ring]
    exact (norm_add_le _ _).trans (by linarith only [hp',hφ'])
  exact ⟨axisAdmissible_of_ball hν hA hg (hp'.trans (by linarith only [hν])) hs,
    axisAdmissible_of_ball hν hA hg hm hs⟩

/-- A complex tilt smaller than a quarter of the reference positive-color
slack is admissible on every long-axis-preserving permutation of the disc. -/
theorem colorAdmissible_orbit {q : Configuration r} {w ν : Fin (r+2) → ℝ} {ρ : ℝ}
    (hw : ∀ i, w i < 0) (hsort : Antitone w) (hclose : ∀ i, |ν i-w i| ≤ Spatial.slack w i/4)
    (hρ : ρ ≤ 1/8) {p : Fin (r+2) → ℂ} (hp : p ∈ EmptyComplex.orbitDisk w ν ρ)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ Spatial.slack w (Fin.succ 0)/4) : ColorAdmissible q p ξ := by
  obtain ⟨σ,hσ,hp⟩ := hp
  have hNeg (i : Fin (r+2)) : (w ∘ σ) i < 0 := hw (σ i)
  have hNear (i : Fin (r+2)) : |(ν ∘ σ) i-(w ∘ σ) i| ≤ EmptyComplex.slack (w ∘ σ) i/4 := hclose (σ i)
  have hP (i : Fin (r+2)) : (p i).re ≤ w (σ i)/2 :=
    EmptyComplex.realPart_le_half hNeg hNear (EmptyComplex.actualDisk_subset_closedDisk hNeg hρ hp) i
  have hP₀ (i : Fin (r+2)) : (p i).re ≤ 0 := (hP i).trans (by linarith only [hw (σ i)])
  have hLog {d : ℕ} (α : PositiveAlphabet r d) : (ξ+spatialLog α p).re < 0 := by
    obtain ⟨j,hj⟩ := α.property
    have hJ : (1:ℝ) ≤ α.val.2.val j.succ := by exact_mod_cast hj
    have hJ₀ : σ j.succ ≠ 0 := fun he => j.succ_ne_zero (σ.injective (he.trans hσ.symm))
    have hJ₁ : Fin.succ (0 : Fin (r+1)) ≤ σ j.succ := by
      change 1 ≤ (σ j.succ).val
      exact Nat.one_le_iff_ne_zero.mpr (fun he => hJ₀ (Fin.ext he))
    have hterm := mul_le_mul_of_nonpos_right hJ (hP₀ j.succ)
    rw [one_mul] at hterm
    have hSum : (∑ k, (α.val.2.val k:ℝ)*(p k).re) ≤ w (Fin.succ 0)/2 := by
      rw [← sum_erase_add _ _ (mem_univ j.succ)]
      have hrest : (∑ k ∈ univ.erase j.succ, (α.val.2.val k:ℝ)*(p k).re) ≤ 0 :=
        sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hP₀ k)
      linarith only [hrest,hterm,hP j.succ,hsort hJ₁]
    have hTilt := (Complex.re_le_norm ξ).trans hξ
    rw [Complex.add_re,show spatialLog α p = complexColorLog p α by rfl,EmptyComplex.colorLog_re]
    rw [positiveSpatialLog_apply]
    linarith only [hTilt,hSum,Spatial.slack_le w (Fin.succ 0),hw (Fin.succ 0)]
  exact ⟨hLog,hLog⟩

/-- Uniform axis admissibility on the orbit of any disc of normalized
radius at most `1/16`, including after the spatial phase move. -/
theorem eventually_axisAdmissible_orbit {r : ℕ} (q : CaseSequence r) (ref : ℕ → Sample r)
    (hr : Assembly.RangeData q) {C η ε : ℝ} (hC : 1 ≤ C) (hη : 0 < η) (hε : ε ≤ 1/64)
    (hgeom : ∀ᶠ n in atTop, ReferenceGeometry (q n) (ref n) C) :
    ∀ᶠ n in atTop, ∀ (ν : Fin (r+2) → ℝ), |ν 0-(ref n).z.v 0| ≤ Spatial.slack (ref n).z.v 0/4 →
      ∀ s₀ ≤ (1-η)*((q n).a:ℝ), ∀ ρ ≤ (1/16:ℝ),
      ∀ p ∈ EmptyComplex.orbitDisk (ref n).z.v ν ρ, ∀ s : ℂ, ‖s-(s₀:ℂ)‖ ≤ (q n).aScale →
      ∀ V : LargeBox.Phases r, ‖V‖ ≤ ((q n).a:ℝ)^ε →
      AxisAdmissible (q n) (p 0) s ∧ AxisAdmissible (q n) (move p ((ref n).phi false V) 0) s := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hCg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 15/64)).comp hr.a_large).eventually_ge_atTop (16*C^3)
  filter_upwards [hgeom,hr.H_large.eventually_ge_atTop (2/η),hr.A_lower,hCg,
    hr.a_large.eventually_ge_atTop 1] with n hg hH hAlo hCg ha₁
  intro ν hclose s₀ hs₀ ρ hρ p hp s hs V hV
  let x := q n
  let A := x.aScale
  let a : ℝ := x.a
  let φ := (ref n).phi false V
  have hA : 0 < A := hr.a_scale_pos n
  have ha : 0 < a := x.a_pos
  have hHead := (hg.actualHead hC' hA ν hclose).1
  have hGap : 2*A ≤ (x.a:ℝ)-s₀ := by
    change 2/η ≤ a/A at hH
    have he := mul_le_mul_of_nonneg_left ((le_div_iff₀ hA).mp hH) hη.le
    rw [show η*(2/η*A) = 2*A by field_simp] at he
    linarith only [he,hs₀]
  have hSq : a^(1/4:ℝ) ≤ √A := by
    refine le_trans ?_ (sqrt_le_sqrt hAlo)
    rw [sqrt_eq_rpow,← rpow_mul ha.le]
    norm_num
  have hRoot : 16*C^3*a^ε ≤ √A := by
    have he : a^ε ≤ a^(1/64:ℝ) := rpow_le_rpow_of_exponent_le ha₁ hε
    calc
      _ ≤ (16*C^3)*a^(1/64:ℝ) := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ a^(15/64:ℝ)*a^(1/64:ℝ) := mul_le_mul_of_nonneg_right hCg (by positivity)
      _ = a^(1/4:ℝ) := by rw [← rpow_add ha]; norm_num
      _ ≤ _ := hSq
  have hφ : |φ 0| ≤ -ν 0/8 := by
    have hP := EmptyTaylor.reference_phase_le x (ref n) hC hA hg.load hg.taylor_head.2.1 hg.widthUpper V
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hP
    change |φ 0| ≤ C^2*‖V‖/(A*√A) at hP
    refine hP.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (sq_nonneg C))
      (by positivity)).trans ?_)
    calc
      _ ≤ 1/(16*C*A) := by
        rw [div_le_div_iff₀ (by positivity : 0 < A*√A) (by positivity : 0 < 16*C*A),one_mul]
        exact (show (C^2*a^ε)*(16*C*A) = (16*C^3*a^ε)*A by ring).le.trans
          ((mul_le_mul_of_nonneg_right hRoot hA.le).trans_eq (mul_comm _ _))
      _ = (1/((2*C)*A))/8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hHead (by norm_num)
  exact axisAdmissible_orbit ((ref n).z.neg 0) hclose hρ hA hGap hp hs φ hφ

end
end Foulkes.FixedScale.Transition.EmptyExpansion
