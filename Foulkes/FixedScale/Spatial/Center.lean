import Foulkes.FixedScale.Spatial.Deform
import Foulkes.FixedScale.Spatial.Mean
import Foulkes.Transition.Box.Gaussian

namespace Foulkes.FixedScale.Spatial
open Finset Real LargeBox Walls Transition
open Saddle (pad)
noncomputable section
variable {k r d : ℕ} {u δ : ℝ} {v : Fin k → ℝ} {p : Fin k → ℂ}

def deformed (u : ℝ) (p : Fin k → ℂ) (α : Atom k d) :=
  Complex.exp (u + ∑ i, (part α i:ℂ)*p i)

theorem deformed_eq (u : ℝ) (v : Fin k → ℝ) (α : Atom k d) :
    deformed u p α = Complex.exp (logAt α u v + increment v p α) := by
  simp only [deformed,logAt,increment,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_sub,sum_sub_distrib]
  congr 1;ring

theorem deformed_norm (hu : u ≤ 0) (hv : ∀ i, v i < 0)
    (hδ : δ ≤ 1/4) (hp : p ∈ disk v (slack v) δ)
    (α : Atom k d) (hα : 1 ≤ ∑ i,part α i) : ‖deformed u p α‖ < 1 := by
  rw [deformed_eq u v,Complex.norm_exp,Complex.add_re,Complex.ofReal_re,exp_lt_one_iff]
  linarith only [Complex.re_le_norm (increment v p α),increment_bound hp α,
    mul_le_mul_of_nonneg_right hδ (distance_nonneg hv α),distance_le hu v α,logAt_neg hu hv hα]

def complexCenter (S : Finset (Atom k d)) (u ψ : ℝ) (φ : Fin k → ℝ) (p : Fin k → ℂ) :=
  ∑ α ∈ S, AtomLog.linear (deformed u p α) (logAt α ψ φ) 1

theorem center_holo {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) (hδ : δ ≤ 1/4) (hp : p ∈ disk v (slack v) δ)
    (ψ : ℝ) (φ : Fin k → ℝ) : DifferentiableAt ℂ (complexCenter S u ψ φ) p := by
  apply DifferentiableAt.fun_sum
  intro α hα
  have hlt := deformed_norm hu hv hδ hp α (hs α hα)
  let θ := logAt α ψ φ
  have hd (t : ℝ) : DifferentiableAt ℂ (fun y => AtomLog.arg (deformed u y α) θ t) p := by
    unfold AtomLog.arg deformed; fun_prop
  have he (t : ℝ) : DifferentiableAt ℂ (fun y => AtomLog.value (deformed u y α) θ t) p :=
    (((hd t).const_sub _).clog (AtomLog.slit θ hlt t)).neg
  have hg : DifferentiableAt ℂ (fun y => AtomLog.density (deformed u y α) θ 0) p := by
    simp only [AtomLog.density,div_eq_mul_inv]
    exact (hd 0).mul (((hd 0).const_sub 1).inv (AtomLog.denom θ hlt 0))
  exact ((he 1).sub (he 0)).sub ((hg.const_mul (Complex.I*θ)).mul_const (↑(1:ℝ)))

variable {S : Finset (Atom (r+2) d)} {v : Fin (r+2) → ℝ} {p : Fin (r+2) → ℂ}

theorem pad_logAt (α : Atom (r+2) d) (u : ℝ) (v : Fin (r+2) → ℝ) :
    affineColorLog α u (pad v) = logAt α u v := Box.Rectangle.affine_of_succ _ _ _ rfl

def base (v : Fin k → ℝ) := fun i => (v i:ℂ)

theorem center_base (S : Finset (Atom (r+2) d)) (u ψ : ℝ) (φ v : Fin (r+2) → ℝ) :
    complexCenter S u ψ φ (base v) = Box.centeredLog S u (pad v) ψ (pad φ) := by
  simp only [Box.centeredLog,Box.atomRadius,pad_logAt,complexCenter,deformed_eq u v,
    increment,base,sub_self,mul_zero,sum_const_zero,add_zero,Complex.ofReal_exp]

theorem center_bound (hs : NonemptyParts S) (hu : u ≤ 0) (hv : ∀ i, v i < 0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hp : p ∈ disk v (slack v) δ)
    (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    ‖complexCenter S u ψ φ p - Box.centeredLog S u (pad v) ψ (pad φ)‖ ≤
      8*δ*Box.pressureQuadratic S u (pad (inflate v)) ψ (pad φ) := by
  simp only [Box.centeredLog,Box.atomRadius,pad_logAt,complexCenter,Box.pressureQuadratic,
    ← sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro α hα
  rw [deformed_eq u v,log_inflate,← mul_assoc (8*δ)]
  exact log_shift (logAt_neg hu hv (hs _ hα)) (distance_nonneg hv α)
    (distance_le hu _ α) hδ hδ' (increment_bound hp α) _

theorem norm_center_bound (hs : NonemptyParts S) (hu : u ≤ 0) (hv : ∀ i, v i < 0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hp : p ∈ disk v (slack v) δ)
    (ψ : ℝ) (φ : Fin (r+2) → ℝ)
    (hcost : 8*δ*Box.pressureQuadratic S u (pad (inflate v)) ψ (pad φ) ≤ 1) :
    ‖Complex.exp (complexCenter S u ψ φ p)‖ ≤
      exp 1 * (‖Box.complexEuler S u (pad v) ψ (pad φ)‖ / Box.realEuler S u (pad v)) := by
  have hc (α) (hα : α ∈ S) : Box.atomRadius u (pad v) α < 1 := by
    rw [Box.atomRadius,pad_logAt]
    exact exp_lt_one_iff.mpr (logAt_neg hu hv (hs _ hα))
  have ht : 0 < Box.realEuler S u (pad v) :=
    prod_pos fun α hα => inv_pos.mpr (sub_pos.mpr (hc α hα))
  have he := (Complex.re_le_norm _).trans ((center_bound hs hu hv hδ hδ' hp ψ φ).trans hcost)
  rw [Complex.sub_re] at he
  have hk : ‖Complex.exp (complexCenter S u ψ φ p)‖ ≤ exp 1 *
      ‖Complex.exp (Box.centeredLog S u (pad v) ψ (pad φ))‖ := by
    rw [Complex.norm_exp,Complex.norm_exp,← exp_add,exp_le_exp]; linarith only [he]
  rw [Box.exp_centeredLog hc,norm_mul,norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos ht] at hk
  simpa [Complex.norm_exp] using hk

end
end Foulkes.FixedScale.Spatial
