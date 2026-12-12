import Foulkes.Transition.Box.Radii

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
open scoped Classical
noncomputable section

variable {r d : ℕ}

/-- The finite Euler product on the angular contour. -/
def complexEuler (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) : ℂ :=
  ∏ α ∈ S, (1-(atomRadius u v α:ℂ)*Complex.exp (Complex.I*affineColorLog α ψ φ))⁻¹

def realEuler (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ) : ℝ :=
  ∏ α ∈ S, (1-atomRadius u v α)⁻¹

def logPressure (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ) : ℝ :=
  ∑ α ∈ S, binaryPotential (affineColorLog α u v)

theorem log_realEuler {S : Finset (Atom r d)} {u : ℝ} {v : Fin (r+3) → ℝ}
    (hp : ∀ α ∈ S, atomRadius u v α < 1) :
    log (realEuler S u v) = logPressure S u v := by
  rw [realEuler,Real.log_prod (fun α hα => inv_ne_zero (sub_pos.mpr (hp α hα)).ne')]
  simp only [log_inv,logPressure,binaryPotential,atomRadius]

def positiveAtoms (r d : ℕ) : Finset (Atom r d) :=
  univ.filter fun α => ∃ i : Fin (r+1), 0 < α.val i.succ.succ

def nonSingletonAtoms (r d : ℕ) : Finset (Atom r d) :=
  univ.filter fun α => 2 ≤ ∑ i : Fin (r+2), α.val i.succ

theorem ratio_loss_le {S : Finset (Atom r d)} {u : ℝ} {v : Fin (r+3) → ℝ}
    (hp : ∀ α ∈ S, atomRadius u v α < 1) (ψ : ℝ) (φ : Fin (r+3) → ℝ) :
    ‖complexEuler S u v ψ φ‖ / realEuler S u v ≤
      exp (-(loss S (atomRadius u v) ψ φ)/4) := by
  rw [complexEuler,realEuler,norm_prod,prod_inv_distrib,div_inv_eq_mul,mul_comm,← prod_mul_distrib,
    loss,← sum_neg_distrib,sum_div,exp_sum]
  apply prod_le_prod₀
  · intro α hα
    exact mul_nonneg (sub_pos.mpr (hp α hα)).le (norm_nonneg _)
  intro α hα
  exact geometric_modulus (exp_pos _).le (hp α hα) _

namespace Rectangle
variable (B : Rectangle r d) {S : Finset (Atom r d)} {u T C κ R K : ℝ}
    {v φ : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ} {ψ : ℝ}

def damping (T C κ K : ℝ) : ℝ := B.floorMass T C κ/(4*K*phaseBound r)

theorem damping_pos (hK : 0 < K) : 0 < B.damping T C κ K :=
  div_pos (floorMass_pos B _ _ _) (mul_pos (mul_pos (by norm_num) hK) phaseBound_pos)

theorem colorbox (hS : B.Coverage S) (h : B.Radii u v e T C κ)
    (hK : 0 < K) (hR : R ≤ K*(∏ i, (B.width i:ℝ)))
    (hp : ∀ α ∈ S, atomRadius u v α < 1) (hφ : φ 0 = 0)
    (hφπ : ∀ i : Fin (r+2), |φ i.succ| ≤ π) (hψ : |ψ| ≤ π) :
    ‖complexEuler S u v ψ φ‖ / realEuler S u v ≤
      exp (-(B.damping T C κ K * R * B.phaseSize ψ φ e)) := by
  have hp' (α : Atom r d) (_ : α ∈ S) : 0 ≤ atomRadius u v α := (exp_pos _).le
  have hf := (B.floorMass_pos T C κ).le
  have hb := B.box_loss ψ φ hS (B.radii_weights h) hf (fun i => (h.odds_pos i).le) hp' hφ hφπ hψ
  have hcard : R ≤ K*(Fintype.card B.Grid:ℝ) := by
    rwa [B.card_grid,Nat.cast_prod]
  have hphase : 0 ≤ B.phaseSize ψ φ e :=
    add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (h.odds_pos i).le (sq_nonneg _))
  have hmul := (mul_le_mul_of_nonneg_right ((div_le_iff₀ hK).mpr
    (hcard.trans_eq (mul_comm _ _))) (mul_nonneg hf hphase))
  have hscaled : (R/K)*(B.floorMass T C κ*B.phaseSize ψ φ e) ≤
      phaseBound r*loss S (atomRadius u v) ψ φ := hmul.trans (by
        simpa only [mul_assoc] using hb)
  refine (ratio_loss_le hp ψ φ).trans (exp_le_exp.mpr ?_)
  rw [neg_div,neg_le_neg_iff]
  unfold damping
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos (mul_pos
    (by norm_num) hK) phaseBound_pos) (by norm_num)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hK] at hscaled
  linarith only [hscaled]

theorem positive_coverage {i : Fin (r+1)} (hi : B.anchor = i.succ) :
    B.Coverage (positiveAtoms r d) := by
  apply B.coverage_of_anchor
  intro α hα
  refine mem_filter.mpr ⟨mem_univ _,i,?_⟩
  rw [hi] at hα
  exact B.offset_pos.trans_le hα

theorem nonSingleton_coverage (hm : 2 ≤ B.offset) :
    B.Coverage (nonSingletonAtoms r d) := by
  apply B.coverage_of_anchor
  intro α hα
  exact mem_filter.mpr ⟨mem_univ _,hm.trans (hα.trans
    (single_le_sum (f:=fun i : Fin (r+2) => α.val i.succ) (fun _ _ => Nat.zero_le _) (mem_univ _)))⟩

theorem full_colorbox (h : B.Radii u v e T C κ)
    (hK : 0 < K) (hR : R ≤ K*(∏ i, (B.width i:ℝ)))
    (hu : u < 0) (hv : ∀ i, v i ≤ 0) (hφ : φ 0 = 0)
    (hφπ : ∀ i : Fin (r+2), |φ i.succ| ≤ π) (hψ : |ψ| ≤ π) :
    ‖complexEuler (d:=d) univ u v ψ φ‖ / realEuler (d:=d) univ u v ≤
      exp (-(B.damping T C κ K * R * B.phaseSize ψ φ e)) := by
  refine B.colorbox (B.coverage_of_anchor fun _ _ => mem_univ _) h hK hR ?_ hφ hφπ hψ
  intro α _
  unfold atomRadius affineColorLog
  exact exp_lt_one_iff.mpr (add_neg_of_neg_of_nonpos hu (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv i)))

theorem positive_colorbox {i : Fin (r+1)} (hi : B.anchor = i.succ)
    (h : B.Radii u v e T C κ)
    (hK : 0 < K) (hR : R ≤ K*(∏ i, (B.width i:ℝ)))
    (hu : u ≤ 0) (hv : ∀ i, v i ≤ 0) (hcolor : ∀ j : Fin (r+1), v j.succ.succ < 0)
    (hφ : φ 0 = 0) (hφπ : ∀ i : Fin (r+2), |φ i.succ| ≤ π) (hψ : |ψ| ≤ π) :
    ‖complexEuler (positiveAtoms r d) u v ψ φ‖ / realEuler (positiveAtoms r d) u v ≤
      exp (-(B.damping T C κ K * R * B.phaseSize ψ φ e)) := by
  refine B.colorbox (B.positive_coverage hi) h hK hR ?_ hφ hφπ hψ
  intro α hα
  obtain ⟨j,hj⟩ := (mem_filter.mp hα).2
  unfold atomRadius affineColorLog
  apply exp_lt_one_iff.mpr
  apply add_neg_of_nonpos_of_neg hu
  refine sum_neg' (fun l _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv l))
    ⟨j.succ.succ,mem_univ _,?_⟩
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hj) (hcolor j)

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
