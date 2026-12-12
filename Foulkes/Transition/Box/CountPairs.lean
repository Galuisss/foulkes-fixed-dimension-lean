import Foulkes.Transition.Box.CountAngles

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
open scoped Classical
noncomputable section

variable {r d : ℕ}

def spatialDegree (α : Atom r d) : ℕ := ∑ i : Fin (r+2), α.val i.succ

def doubleAtom (α : Atom r d) (h : 2*spatialDegree α ≤ d) : Atom r d :=
  Rectangle.complete (fun i => 2*α.val i.succ) (by rw [← mul_sum]; exact h)

def countPartner (α : Atom r d) : Atom r d :=
  if h : 2*spatialDegree α ≤ d then doubleAtom α h else α

theorem doubleAtom_succ (α : Atom r d) (h : 2*spatialDegree α ≤ d) (i : Fin (r+2)) :
    (doubleAtom α h).val i.succ = 2*α.val i.succ := rfl

theorem spatialDegree_double (α : Atom r d) (h : 2*spatialDegree α ≤ d) :
    spatialDegree (doubleAtom α h) = 2*spatialDegree α := by
  simp only [spatialDegree,doubleAtom_succ,mul_sum]

theorem countPartner_injOn {H : Finset (Atom r d)} (hh : ∀ α ∈ H, 2*spatialDegree α ≤ d) :
    Set.InjOn (@countPartner r d) (↑H : Set (Atom r d)) := by
  intro α hα β hβ h
  have hα' := hh α hα
  have hβ' := hh β hβ
  simp only [countPartner,dite_eq_left hα',dite_eq_left hβ'] at h
  apply Spatial.part_injective
  funext i
  have h' := congrArg (fun a : Atom r d => a.val i.succ) h
  simp only [doubleAtom_succ] at h'
  change α.val i.succ = β.val i.succ
  omega

theorem doubleAtom_affine {α : Atom r d} (h : 2*spatialDegree α ≤ d) (u : ℝ)
    (v : Fin (r+3) → ℝ) (hv : v 0 = 0) :
    affineColorLog (doubleAtom α h) u v = 2*affineColorLog α u v-u := by
  simp only [Rectangle.affine_of_succ _ _ _ hv,doubleAtom_succ,Nat.cast_mul,Nat.cast_ofNat,
    mul_assoc,← mul_sum]
  ring

theorem atomRadius_double_bounds {α : Atom r d} (h : 2*spatialDegree α ≤ d) {u : ℝ}
    {v : Fin (r+3) → ℝ} (hu : u ≤ 0) (hv₀ : v 0 = 0) (hv : ∀ i, v i ≤ 0) :
    (atomRadius u v α)^2 ≤ atomRadius u v (doubleAtom α h) ∧
      atomRadius u v (doubleAtom α h) ≤ atomRadius u v α := by
  unfold atomRadius
  rw [doubleAtom_affine h u v hv₀,← exp_nat_mul]
  refine ⟨exp_le_exp.mpr (by norm_cast; linarith only [hu]),exp_le_exp.mpr ?_⟩
  have hh : affineColorLog α u v ≤ u := by
    unfold affineColorLog
    exact add_le_of_nonpos_right (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv i))
  linarith only [hh]

theorem variance_partner_lower {p q : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1)
    (hq : p^2 ≤ q) (hq1 : q ≤ p) : variance p/8 ≤ variance q := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hqgap : 0 < 1-q := sub_pos.mpr (hq1.trans_lt hp1)
  have hpgap : 0 < 1-p := sub_pos.mpr hp1
  have hl : p/2 ≤ q := (by nlinarith only [mul_le_mul_of_nonneg_left hp hp0] : p/2 ≤ p^2).trans hq
  have hh : 1-q ≤ 2*(1-p) := by nlinarith only [hq,sq_nonneg (1-p)]
  calc
    _ = (p/2)/(2*(1-p))^2 := by
      unfold variance
      field_simp
      ring
    _ ≤ _ := by
      unfold variance
      exact div_le_div₀ ((div_nonneg hp0 (by norm_num : (0:ℝ) ≤ 2)).trans hl) hl (sq_pos_of_pos hqgap)
        (pow_le_pow_left₀ hqgap.le hh 2)

def highAtoms (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ) :=
  S.filter fun α => (1:ℝ)/2 ≤ atomRadius u v α

theorem doubled_count_bound {S : Finset (Atom r d)} {u ψ : ℝ} {v φ : Fin (r+3) → ℝ}
    (hu : u < 0) (hv₀ : v 0 = 0) (hv : ∀ i, v i ≤ 0) (hφ : φ 0 = 0) (hψ : |ψ| ≤ π)
    (hroom : ∀ α ∈ highAtoms S u v, 2*spatialDegree α ≤ d)
    (hS : ∀ α ∈ highAtoms S u v, countPartner α ∈ S) :
    ‖complexEuler S u v ψ φ‖/realEuler S u v ≤
      exp (-(highVariance (highAtoms S u v) u v*countPenalty (countPole u) ψ)/4) := by
  have hsub : highAtoms S u v ⊆ S := filter_subset _ _
  refine count_pairing_bound (countPole_pos hu) hψ (fun α _ => atom_gap_ge_countPole hv α)
    hsub countPartner (countPartner_injOn hroom) hS ?_ ?_
  · intro α hα
    have ha := (mem_filter.mp hα).2
    have hd := hroom α hα
    rw [countPartner,dite_eq_left hd]
    have hp := atom_gap_ge_countPole (u:=u) hv α
    have hb := atomRadius_double_bounds hd hu.le hv₀ hv
    exact variance_partner_lower ha (hp.trans_lt (by linarith only [countPole_pos hu])) hb.1 hb.2
  · intro α hα
    rw [countPartner,dite_eq_left (hroom α hα),doubleAtom_affine _ ψ φ hφ]
    ring

theorem highAtoms_degree {S : Finset (Atom r d)} {B : Rectangle r d} {u c U A : ℝ}
    {v : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ} (h : B.UpperRadii u v e c U)
    (hA : 0 < A) (hm : ∀ i, (B.width i:ℝ) ≤ A)
    (hd : 2*((log 2)*A/c) ≤ d) (α : Atom r d) (hα : α ∈ highAtoms S u v) :
    2*spatialDegree α ≤ d := by
  have hp := log_le_log (by norm_num : (0:ℝ) < 1/2) (mem_filter.mp hα).2
  rw [atomRadius,log_exp,log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),log_one,zero_sub,
    Rectangle.affine_of_succ _ _ _ h.gauge] at hp
  have hpt (i : Fin (r+2)) : (α.val i.succ:ℝ)*v i.succ ≤ (α.val i.succ:ℝ)* -(c/A) := by
    have hw : 0 < (B.width i:ℝ) := Nat.cast_pos.mpr (B.width_pos i)
    exact mul_le_mul_of_nonneg_left ((h.spatial i).trans
      (neg_le_neg (div_le_div_of_nonneg_left h.decay.le hw (hm i)))) (Nat.cast_nonneg _)
  have hs := sum_le_sum (s:=univ) (fun i _ => hpt i)
  rw [← sum_mul] at hs
  have hsp : (spatialDegree α:ℝ) ≤ (log 2)*A/c := by
    apply (le_div_iff₀ h.decay).2
    have hsum : (spatialDegree α:ℝ) = ∑ i : Fin (r+2), (α.val i.succ:ℝ) := by
      unfold spatialDegree
      push_cast
      rfl
    have ht := mul_le_mul_of_nonneg_left hs hA.le
    have hs' := mul_le_mul_of_nonneg_left hp hA.le
    have hu := mul_nonpos_of_nonneg_of_nonpos hA.le h.count
    have hr : A*((∑ i : Fin (r+2), (α.val i.succ:ℝ))* -(c/A)) =
      -(∑ i : Fin (r+2), (α.val i.succ:ℝ))*c := by field_simp
    rw [hr] at ht
    rw [hsum]
    linarith only [ht,hs',hu]
  exact_mod_cast (mul_le_mul_of_nonneg_left hsp (by norm_num : (0:ℝ) ≤ 2)).trans hd

theorem nonSingleton_partner {r d : ℕ} {α : Atom r d} {u : ℝ} {v : Fin (r+3) → ℝ}
    (h : α ∈ highAtoms (nonSingletonAtoms r d) u v) (hd : 2*spatialDegree α ≤ d) :
    countPartner α ∈ nonSingletonAtoms r d := by
  have hh : 2 ≤ spatialDegree α := (mem_filter.mp (mem_filter.mp h).1).2
  rw [countPartner,dite_eq_left hd]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change 2 ≤ spatialDegree (doubleAtom α hd)
  rw [spatialDegree_double]
  omega

end
end Foulkes.FixedScale.Transition.Box
