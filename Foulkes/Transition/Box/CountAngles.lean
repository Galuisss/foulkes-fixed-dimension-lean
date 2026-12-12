import Foulkes.Transition.Box.CountVariance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
open scoped Classical
noncomputable section

variable {r d : ℕ}

def variance (p : ℝ) := p/(1-p)^2

theorem variance_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ variance p :=
  div_nonneg hp (sq_nonneg _)

def gaussianLoss (p t : ℝ) := log (1+2*variance p*deficit t)

theorem gaussianLoss_nonneg {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    0 ≤ gaussianLoss p t :=
  log_nonneg (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (variance_nonneg hp)) (deficit_nonneg t)))

theorem geometric_modulus_eq {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (t : ℝ) :
    (1-p)*‖(1-(p:ℂ)*Complex.exp (Complex.I*t))⁻¹‖ = exp (-(gaussianLoss p t)/2) := by
  let D := ‖1-(p:ℂ)*Complex.exp (Complex.I*t)‖
  let B := 1+2*variance p*deficit t
  have hgap := sub_pos.mpr hp'
  have hB : 0 < B := zero_lt_one.trans_le (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (variance_nonneg hp)) (deficit_nonneg t)))
  have hsq : D^2 = (1-p)^2+2*p*deficit t := by
    unfold D deficit
    rw [Complex.sq_norm,Complex.normSq_apply,mul_comm Complex.I]
    simp
    linarith only [congrArg (fun z : ℝ => p^2*z) (sin_sq_add_cos_sq t)]
  have hD : 0 < D := by
    have hd : 0 ≤ D := norm_nonneg _
    have hm := mul_nonneg (show 0 ≤ 2*p by positivity) (deficit_nonneg t)
    have hpD : 0 < D^2 := by rw [hsq]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hgap) hm
    by_contra! hn
    have he : D = 0 := le_antisymm hn hd
    simp [he] at hpD
  have hfact : D^2 = (1-p)^2*B := by
    rw [hsq]
    unfold B variance
    field_simp
  have hlu := congrArg log hfact
  rw [log_pow,log_mul (sq_pos_of_pos hgap).ne' hB.ne',log_pow] at hlu
  rw [norm_inv]
  change (1-p)*D⁻¹ = exp (-(log B)/2)
  apply strictMonoOn_log.injOn (mul_pos hgap (inv_pos.mpr hD)) (exp_pos _)
  rw [log_mul hgap.ne' (inv_pos.mpr hD).ne',log_inv,log_exp]
  norm_num at hlu
  linarith only [hlu]

def contourLoss (S : Finset (Atom r d)) (u ψ : ℝ) (v φ : Fin (r+3) → ℝ) :=
  ∑ α ∈ S, gaussianLoss (atomRadius u v α) (affineColorLog α ψ φ)

theorem euler_ratio_eq {S : Finset (Atom r d)} {u ψ : ℝ} {v φ : Fin (r+3) → ℝ}
    (hp : ∀ α ∈ S, atomRadius u v α < 1) :
    ‖complexEuler S u v ψ φ‖ / realEuler S u v = exp (-(contourLoss S u ψ v φ)/2) := by
  rw [complexEuler,realEuler,norm_prod,prod_inv_distrib,div_inv_eq_mul,mul_comm,← prod_mul_distrib,
    contourLoss,← sum_neg_distrib,sum_div,exp_sum]
  exact prod_congr rfl fun α hα => geometric_modulus_eq (exp_pos _).le (hp α hα) _

theorem log_concave_scale {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*log (1+a) ≤ log (1+t*a) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (x:=1) (y:=1+a)
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (by norm_num))
    (Set.mem_Ioi.mpr (add_pos_of_pos_of_nonneg zero_lt_one ha))
    (sub_nonneg.mpr ht') ht (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add] at h
  exact h.trans_eq (congrArg log (by ring))

def countPenalty (δ ψ : ℝ) := δ^2*log (1+ψ^2/(4*π^2*δ^2))

theorem pair_gaussianLoss_lower {p q δ a b ψ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1-δ) (hq : 0 ≤ q) (hδ : 0 < δ)
    (hpair : variance p/8 ≤ variance q) (hangle : 2*a-b = ψ) (hψ : |ψ| ≤ π) :
    variance p * countPenalty δ ψ ≤ gaussianLoss p a+gaussianLoss q b := by
  let x := variance p
  let y := variance q
  let k := ψ^2/(4*π^2)
  have hx : 0 ≤ x := variance_nonneg hp
  have hy : 0 ≤ y := variance_nonneg hq
  have hk : 0 ≤ k := by unfold k; positivity
  have hδ2 := sq_pos_of_pos hδ
  have hb : δ ≤ 1-p := by linarith only [hp']
  have hmax : x*δ^2 ≤ 1 := by
    unfold x variance
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (hδ.trans_le hb))]
    rw [one_mul]
    exact (mul_le_of_le_one_left hδ2.le (by linarith only [hp',hδ])).trans
      (pow_le_pow_left₀ hδ.le hb _)
  have hcos : 2/π^2*ψ^2 ≤ deficit ψ := by
    unfold deficit
    linarith only [Real.cos_le_one_sub_mul_cos_sq hψ]
  have htwo := count_isolated a b
  rw [hangle] at htwo
  have hpairs : k*x ≤ 2*x*deficit a+2*y*deficit b := by
    have h₁ := mul_le_mul_of_nonneg_left htwo hx
    have h₂ := mul_le_mul_of_nonneg_left hcos hx
    have h₃ := mul_le_mul_of_nonneg_right hpair (deficit_nonneg b)
    change x/8*deficit b ≤ y*deficit b at h₃
    have he : k*x = (x*(2/π^2*ψ^2))/8 := by unfold k; ring
    calc
      _ ≤ (x*(8*deficit a+2*deficit b))/8 := by
        rw [he]
        exact div_le_div_of_nonneg_right (h₂.trans h₁) (by norm_num)
      _ ≤ _ := by linarith only [h₃,mul_nonneg hx (deficit_nonneg a)]
  have h₁₀ : 0 ≤ 2*x*deficit a := mul_nonneg (mul_nonneg (by norm_num) hx) (deficit_nonneg _)
  have h₂₀ : 0 ≤ 2*y*deficit b := mul_nonneg (mul_nonneg (by norm_num) hy) (deficit_nonneg _)
  have hlog : log (1+k*x) ≤ gaussianLoss p a+gaussianLoss q b := by
    unfold gaussianLoss
    change log (1+k*x) ≤ log (1+2*x*deficit a)+log (1+2*y*deficit b)
    have h₁p := add_pos_of_pos_of_nonneg zero_lt_one h₁₀
    have h₂p := add_pos_of_pos_of_nonneg zero_lt_one h₂₀
    rw [← log_mul h₁p.ne' h₂p.ne']
    apply log_le_log (by positivity)
    linarith only [hpairs,mul_nonneg h₁₀ h₂₀]
  have hlog' := log_concave_scale (div_nonneg hk hδ2.le) (mul_nonneg hx hδ2.le) hmax
  have harg : x*δ^2*(k/δ^2) = k*x := by field_simp
  rw [harg] at hlog'
  refine le_trans ?_ hlog
  unfold countPenalty
  change x*(δ^2*log (1+ψ^2/(4*π^2*δ^2))) ≤ _
  rw [← div_div,← mul_assoc]
  exact hlog'

def highVariance (H : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ) :=
  ∑ α ∈ H, variance (atomRadius u v α)

theorem count_pairing_bound {S H : Finset (Atom r d)} {u ψ δ : ℝ} {v φ : Fin (r+3) → ℝ}
    (hδ : 0 < δ) (hψ : |ψ| ≤ π) (hp : ∀ α ∈ S, atomRadius u v α ≤ 1-δ)
    (hHS : H ⊆ S) (f : Atom r d → Atom r d) (hf : Set.InjOn f H)
    (hS : ∀ α ∈ H, f α ∈ S)
    (hV : ∀ α ∈ H, variance (atomRadius u v α)/8 ≤ variance (atomRadius u v (f α)))
    (hθ : ∀ α ∈ H, 2*affineColorLog α ψ φ-affineColorLog (f α) ψ φ = ψ) :
    ‖complexEuler S u v ψ φ‖/realEuler S u v ≤
      exp (-(highVariance H u v*countPenalty δ ψ)/4) := by
  have hh := sum_le_sum (s:=H) fun α hα => pair_gaussianLoss_lower (exp_pos _).le
    (hp α (hHS hα)) (exp_pos _).le hδ (hV α hα) (hθ α hα) hψ
  rw [← sum_mul,sum_add_distrib] at hh
  have he : ∑ α ∈ H.image f, gaussianLoss (atomRadius u v α) (affineColorLog α ψ φ) =
      ∑ α ∈ H, gaussianLoss (atomRadius u v (f α)) (affineColorLog (f α) ψ φ) := sum_image hf
  change (∑ α ∈ H, variance (atomRadius u v α))*countPenalty δ ψ ≤
    (∑ α ∈ H, gaussianLoss (atomRadius u v α) (affineColorLog α ψ φ)) +
      ∑ α ∈ H, gaussianLoss (atomRadius u v (f α)) (affineColorLog (f α) ψ φ) at hh
  rw [← he] at hh
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun α =>
    gaussianLoss (atomRadius u v α) (affineColorLog α ψ φ)) hHS
    (fun _ _ _ => gaussianLoss_nonneg (exp_pos _).le _)
  have h₂ : ∑ α ∈ H.image f, gaussianLoss (atomRadius u v α) (affineColorLog α ψ φ) ≤
      contourLoss S u ψ v φ := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => gaussianLoss_nonneg (exp_pos _).le _)
    intro α hα
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hα
    exact hS j hj
  rw [euler_ratio_eq (fun α hα => (hp α hα).trans_lt (by linarith only [hδ]))]
  apply exp_le_exp.mpr
  change -(contourLoss S u ψ v φ)/2 ≤ -((∑ α ∈ H, variance (atomRadius u v α))*countPenalty δ ψ)/4
  unfold contourLoss at *
  linarith only [hh,h₁,h₂]

end
end Foulkes.FixedScale.Transition.Box
