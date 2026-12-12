import Foulkes.Transition.EmptyOrder.Color
import Foulkes.FixedScale.Spatial.Variance

namespace Foulkes.FixedScale.Transition.EmptyOrder

open Finset Real Spatial
open scoped Classical

noncomputable section

variable {r d : ℕ}

private theorem density_abs_bound {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    |binaryDensity a-binaryDensity b| ≤ (binaryCurvature a+binaryCurvature b)*|a-b| := by
  let q := binaryDensity a-binaryDensity b
  let s := binaryCurvature a+binaryCurvature b
  have hs : 0 < s := add_pos (curvature_pos ha) (curvature_pos hb)
  by_cases hq : |q| = 0
  · change |q| ≤ s*|a-b|
    rw [hq]
    positivity
  have hh : q^2 ≤ (a-b)*q*s := (div_le_iff₀ hs).mp (density_change ha hb)
  have hu := mul_le_mul_of_nonneg_right (le_abs_self ((a-b)*q)) hs.le
  rw [abs_mul] at hu
  change |q| ≤ s*|a-b|
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hq))
  rw [← sq,sq_abs]
  exact hh.trans (hu.trans_eq (by ring))

private theorem positiveAtoms_card_le (r d : ℕ) :
    ((Box.positiveAtoms r d).card:ℝ) ≤ ((d:ℝ)+1)^(r+2) := by
  let f (α : ↥(Box.positiveAtoms r d)) (i : Fin (r+2)) : Fin (d+1) :=
    ⟨part α.val i,Nat.lt_succ_of_le (part_le α.val i)⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply part_injective
    funext i
    exact congrArg Fin.val (congrFun h i)
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  exact_mod_cast hh

private theorem log_swap_le {w : Fin (r+2) → ℝ} (ξ : ℝ) (i j : Fin (r+2))
    (α : Atom (r+2) d) :
    |logAt α ξ w - logAt α ξ (w ∘ Equiv.swap i j)| ≤ (d:ℝ)*|w i-w j| := by
  let σ := Equiv.swap i j
  have hswap (k : Fin (r+2)) : |w k-w (σ k)| ≤ |w i-w j| := by
    by_cases hk : k=i
    · subst k
      simp [σ]
    by_cases hk' : k=j
    · subst k
      rw [show σ j = i by simp [σ],abs_sub_comm]
    simp [σ,Equiv.swap_apply_of_ne_of_ne hk hk']
  have he : logAt α ξ w-logAt α ξ (w ∘ σ) = ∑ k, (part α k:ℝ)*(w k-w (σ k)) := by
    simp only [logAt,Function.comp_apply,mul_sub,sum_sub_distrib,add_sub_add_left_eq_sub]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs := sum_le_sum (s:=univ) (fun k _ => show
      |(part α k:ℝ)*(w k-w (σ k))| ≤ (part α k:ℝ)*|w i-w j| by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hswap k) (Nat.cast_nonneg _))
  rw [← sum_mul,← Nat.cast_sum] at hs
  have hcap : ∑ k, part α k ≤ d := (Nat.le_add_left _ _).trans (part_total α).le
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (abs_nonneg _))

private theorem atom_curvature_le {w : Fin (r+2) → ℝ} (hw : ∀ k, w k < 0)
    {ξ D : ℝ} (hξ : ξ ≤ 0) (hD : 0 < D) (hgap : ∀ k ≠ 0, 1/D ≤ 1-exp (w k))
    {α : Atom (r+2) d} (hα : α ∈ Box.positiveAtoms r d) :
    binaryCurvature (logAt α ξ w) ≤ D^2 := by
  obtain ⟨k,hk,hαk⟩ := mem_positiveAtoms_iff.mp hα
  have hl : logAt α ξ w ≤ w k := by
    have h := single_le_sum (s:=univ) (f:=fun i => -((part α i:ℝ)*w i))
      (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hw i).le))
      (mem_univ k)
    have hm : (1:ℝ) ≤ part α k := by exact_mod_cast hαk
    have h₁ := mul_le_mul_of_nonpos_right hm (hw k).le
    rw [one_mul] at h₁
    rw [sum_neg_distrib] at h
    unfold logAt
    linarith only [h,h₁,hξ]
  have hg := (hgap k hk).trans (sub_le_sub_left (exp_le_exp.mpr hl) 1)
  have he := exp_le_one_iff.mpr (hl.trans (hw k).le)
  unfold binaryCurvature
  refine (div_le_div₀ zero_le_one he (sq_pos_of_pos (div_pos zero_lt_one hD))
    (pow_le_pow_left₀ (div_nonneg zero_le_one hD.le) hg 2)).trans_eq ?_
  field_simp

theorem positiveSpatialLoad_diff_le (d : ℕ) {w : Fin (r+2) → ℝ} (hw : ∀ k, w k < 0)
    {ξ D : ℝ} (hξ : ξ ≤ 0) (hD : (d:ℝ)+1 ≤ D)
    (hgap : ∀ k ≠ 0, 1/D ≤ 1-exp (w k)) {i j : Fin (r+2)} (hi : i ≠ 0) (hj : j ≠ 0) :
    positiveSpatialLoad d w ξ i-positiveSpatialLoad d w ξ j ≤
      2*D^(r+6)*|w i-w j| := by
  let σ := Equiv.swap i j
  let v := w ∘ σ
  let S := Box.positiveAtoms r d
  let δ := |w i-w j|
  have hD₀ : 0 < D := (by positivity : 0 < (d:ℝ)+1).trans_le hD
  have hD₁ : (d:ℝ) ≤ D := by linarith only [hD]
  have hσ : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)
  have hv (k : Fin (r+2)) : v k < 0 := hw (σ k)
  have hvGap (k : Fin (r+2)) (hk : k ≠ 0) : 1/D ≤ 1-exp (v k) :=
    hgap (σ k) (fun he => hk (σ.injective (he.trans hσ.symm)))
  have hLoad := positiveSpatialLoad_relabel d w ξ σ hσ i
  rw [show σ i = j by simp [σ]] at hLoad
  change positiveSpatialLoad d v ξ i = positiveSpatialLoad d w ξ j at hLoad
  rw [← hLoad,positiveSpatialLoad_eq_atom_load,positiveSpatialLoad_eq_atom_load,load,load,
    ← sum_sub_distrib]
  simp only [← mul_sub]
  have hδ : 0 ≤ δ := abs_nonneg _
  have hpoint (α : Atom (r+2) d) (hα : α ∈ S) :
      (part α i:ℝ)*(binaryDensity (logAt α ξ w)-binaryDensity (logAt α ξ v)) ≤ 2*D^4*δ := by
    have ha := logAt_neg hξ hw (positiveAtoms_nonemptyParts α hα)
    have hb := logAt_neg hξ hv (positiveAtoms_nonemptyParts α hα)
    have h₁ := atom_curvature_le hw hξ hD₀ hgap hα
    have h₂ := atom_curvature_le hv hξ hD₀ hvGap hα
    have ha' : |logAt α ξ w-logAt α ξ v| ≤ D*δ :=
      (log_swap_le ξ i j α).trans (mul_le_mul_of_nonneg_right hD₁ hδ)
    have he := (density_abs_bound ha hb).trans (mul_le_mul (add_le_add h₁ h₂) ha'
      (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hw' : (part α i:ℝ) ≤ D := (Nat.cast_le.mpr (part_le α i)).trans hD₁
    calc
      _ ≤ (part α i:ℝ)*|binaryDensity (logAt α ξ w)-binaryDensity (logAt α ξ v)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ D*((D^2+D^2)*(D*δ)) := mul_le_mul hw' he (abs_nonneg _) hD₀.le
      _ = _ := by ring
  have hs := sum_le_sum (s:=S) hpoint
  rw [sum_const,nsmul_eq_mul] at hs
  have hc := (positiveAtoms_card_le r d).trans (pow_le_pow_left₀ (by positivity) hD (r+2))
  exact hs.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by
    rw [show r+6 = (r+2)+4 by omega,pow_add]
    ring))

theorem mixedSpatialLoad_diff_le {x : Configuration r} {w : Fin (r+2) → ℝ} (hw : ∀ k, w k < 0)
    {t s ξ D : ℝ} (ht : t ∈ Set.Icc 0 1) (hξ : ξ ≤ 0) (hD : (x.b:ℝ)+1 ≤ D)
    (hgap : ∀ k ≠ 0, 1/D ≤ 1-exp (w k)) {i j : Fin (r+2)} (hi : i ≠ 0) (hj : j ≠ 0) :
    mixedSpatialLoad x t s ξ w i-mixedSpatialLoad x t s ξ w j ≤ 2*D^(r+6)*|w i-w j| := by
  have hA : (x.a:ℝ)+1 ≤ D := by
    exact (add_le_add_left (Nat.cast_le.mpr x.a_le_b) 1).trans hD
  have ha := mul_le_mul_of_nonneg_left (positiveSpatialLoad_diff_le x.a hw hξ hA hgap hi hj)
    (sub_nonneg.mpr ht.2)
  have hb := mul_le_mul_of_nonneg_left (positiveSpatialLoad_diff_le x.b hw hξ hD hgap hi hj) ht.1
  simp only [mixedSpatialLoad,ite_eq_right hi,ite_eq_right hj,zero_add]
  linarith only [ha,hb]

end
end Foulkes.FixedScale.Transition.EmptyOrder
