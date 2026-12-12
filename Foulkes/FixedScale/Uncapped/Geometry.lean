import Foulkes.FixedScale.Uncapped.Error
import Foulkes.FixedScale.Spatial.Count

open scoped BigOperators Classical
open Finset Real MvPolynomial Foulkes.Finite

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

def readRadii {t : ℕ} (v : Fin (t+1) → ℝ) : Fin (t+1) → ℝ :=
  Fin.cons (exp (v 0)) (fun i ↦ exp (v i.succ-v 0))

theorem readRadii_pos {t : ℕ} (v : Fin (t+1) → ℝ) (i : Fin (t+1)) : 0 < readRadii v i := by
  cases i using Fin.cases <;> exact exp_pos _

theorem readRadii_le_one {t : ℕ} {v : Fin (t+1) → ℝ} (h₀ : v 0 ≤ 0) (hs : ∀ i, v i ≤ v 0)
    (i : Fin (t+1)) : readRadii v i ≤ 1 := by
  cases i using Fin.cases with
  | zero => exact exp_le_one_iff.mpr h₀
  | succ j => exact exp_le_one_iff.mpr (sub_nonpos.mpr (hs j.succ))

def partLog {k : ℕ} (v : Fin k → ℝ) (m : Fin k →₀ ℕ) : ℝ :=
  ∑ i, (m i : ℝ)*v i

theorem shiftedValue_eq_exp {t : ℕ} (v : Fin (t+1) → ℝ) (m : Fin (t+1) →₀ ℕ) (hm : 1 ≤ m.degree) :
    shiftedValue (readRadii v) m = exp (partLog v m-v 0) := by
  unfold shiftedValue readRadii partLog
  simp only [Fin.cons_zero,Fin.cons_succ,← exp_nat_mul,← exp_sum,← exp_add]
  congr 1
  rw [Nat.cast_sub hm,Nat.cast_one,Finsupp.degree_eq_sum,Nat.cast_sum,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

def asSpatialAtom {t B : ℕ} (m : NonconstantIndex t B) : Spatial.Atom (t+1) B :=
  ⟨Fin.cons (B-m.val.val.degree) (fun i ↦ m.val.val i), Finset.mem_piAntidiag.mpr ⟨by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← Finsupp.degree_eq_sum]
    exact Nat.sub_add_cancel m.val.property.2,by simp⟩⟩

@[simp] theorem asSpatialAtom_apply {t B : ℕ} (m : NonconstantIndex t B) (i : Fin (t+1)) :
    Spatial.part (asSpatialAtom m) i = m.val.val i := rfl

theorem asSpatialAtom_injective {t B : ℕ} :
    Function.Injective (asSpatialAtom : NonconstantIndex t B → Spatial.Atom (t+1) B) := by
  intro m n h
  apply Subtype.ext
  apply Subtype.ext
  ext i
  exact congrArg (fun α : Spatial.Atom (t+1) B ↦ Spatial.part α i) h

theorem quarter_width_le {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i < 0) (i : Fin k) :
    Spatial.width (fun j ↦ v j/4) i ≤ 4*Spatial.width v i := by
  let q := exp (v i/4)
  have hq : 0 < q := exp_pos _
  have hq' : q < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (hv i) (by norm_num))
  have hpow : q^4 = exp (v i) := by
    unfold q
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  have h₄ : (1-q^4) ≤ 4*(1-q) := by
    rw [show (1-q^4) = (1-q)*(1+q+q^2+q^3) by ring]
    have hsum := add_le_add (add_le_add (show 1+q ≤ (2 : ℝ) by linarith only [hq'.le])
      (pow_le_one₀ (n := 2) hq.le hq'.le)) (pow_le_one₀ (n := 3) hq.le hq'.le)
    simpa only [mul_comm (1-q) 4] using mul_le_mul_of_nonneg_left
      (show 1+q+q^2+q^3 ≤ (4 : ℝ) by norm_num at hsum ⊢; exact hsum) (sub_nonneg.mpr hq'.le)
  change (1-q)⁻¹ ≤ 4*(1-exp (v i))⁻¹
  rw [← hpow,← one_div,← one_div,mul_one_div]
  apply (div_le_div_iff₀ (sub_pos.mpr hq') (sub_pos.mpr (pow_lt_one₀ hq.le hq' (by decide)))).2
  simpa only [one_mul] using h₄

theorem quarter_volume_le {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i < 0) :
    Spatial.volume (fun i ↦ v i/4) ≤ 4^k*Spatial.volume v := by
  unfold Spatial.volume
  calc
    _ ≤ ∏ i, 4*Spatial.width v i := Finset.prod_le_prod₀
      (fun i _ ↦ (zero_le_one.trans (Spatial.width_ge (fun j ↦ div_neg_of_neg_of_pos (hv j) (by norm_num)) i)))
      (fun i _ ↦ quarter_width_le hv i)
    _ = _ := by simp [Finset.prod_mul_distrib]

theorem partLog_le_head {t : ℕ} {v : Fin (t+1) → ℝ} (hhead : ∀ i, v i ≤ v 0)
    (m : Fin (t+1) →₀ ℕ) : partLog v m ≤ (m.degree : ℝ)*v 0 := by
  unfold partLog
  rw [Finsupp.degree_eq_sum,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hhead i) (Nat.cast_nonneg _))

/-- Extract a fixed fraction of the weight of each oversized atom
before comparing the remaining sum to an ordinary geometric box. -/
theorem oversizedSum_spatial_le {t a B : ℕ} (ha : 1 ≤ a)
    {v : Fin (t+1) → ℝ} (hv : ∀ i, v i < 0) (hhead : ∀ i, v i ≤ v 0) :
    oversizedSum t a B (readRadii v) ≤ exp (v 0*a/4)*4^(t+1)*Spatial.volume v := by
  let w (i : Fin (t+1)) (n : ℕ) := exp (v i/4)^n
  let f (m : OversizedParts t a B) := asSpatialAtom m.val
  have hf : Function.Injective f := fun _ _ hh ↦ Subtype.ext (asSpatialAtom_injective hh)
  have hSmall (m : OversizedParts t a B) :
      shiftedValue (readRadii v) m.val.val.val ≤ exp (v 0*a/4)*∏ i, w i (Spatial.part (f m) i) := by
    let e := m.val.val.val
    have hdeg : a < e.degree := m.property
    have ha' : (a : ℝ) ≤ e.degree := by exact_mod_cast hdeg.le
    have htwo : (2 : ℝ) ≤ e.degree := by exact_mod_cast (show 2 ≤ e.degree by omega)
    have h1 := partLog_le_head hhead e
    have h2 := h1.trans (mul_le_mul_of_nonpos_right htwo (hv 0).le)
    have h3 := h1.trans (mul_le_mul_of_nonpos_right ha' (hv 0).le)
    rw [shiftedValue_eq_exp v e (by omega)]
    simp only [w,f,asSpatialAtom_apply,← exp_nat_mul,← exp_sum,← exp_add]
    apply exp_le_exp.mpr
    change partLog v e-v 0 ≤ v 0*a/4+∑ i, (e i : ℝ)*(v i/4)
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    change partLog v e-v 0 ≤ v 0*a/4+partLog v e/4
    nlinarith only [h2,h3]
  have hbox : (∑ m : OversizedParts t a B, ∏ i, w i (Spatial.part (f m) i)) ≤
      ∏ i, ∑ n ∈ Finset.range (B+1), w i n := by
    let F (α : Spatial.Atom (t+1) B) := ∏ i, w i (Spatial.part α i)
    change (∑ m : OversizedParts t a B, F (f m)) ≤ _
    rw [← Finset.sum_image (f := F) (g := f) hf.injOn]
    exact Spatial.box_sum _ w (fun i n ↦ pow_nonneg (exp_pos _).le _)
  have hbox' : (∏ i, ∑ n ∈ Finset.range (B+1), w i n) ≤ Spatial.volume (fun i ↦ v i/4) := by
    unfold Spatial.volume
    apply Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg (fun _ _ ↦ pow_nonneg (exp_pos _).le _))
    intro i _
    let q := exp (v i/4)
    change (∑ n ∈ Finset.range (B+1), q^n) ≤ (1-q)⁻¹
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (hv i) (by norm_num))))).2
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (exp_pos _).le _)
  unfold oversizedSum
  calc
    _ ≤ ∑ m : OversizedParts t a B, exp (v 0*a/4)*∏ i, w i (Spatial.part (f m) i) := Finset.sum_le_sum (fun m _ ↦ hSmall m)
    _ = exp (v 0*a/4)*(∑ m : OversizedParts t a B, ∏ i, w i (Spatial.part (f m) i)) := by rw [Finset.mul_sum]
    _ ≤ exp (v 0*a/4)*(4^(t+1)*Spatial.volume v) := mul_le_mul_of_nonneg_left
      (hbox.trans (hbox'.trans (quarter_volume_le hv))) (exp_pos _).le
    _ = _ := by ring

end
end Foulkes.FixedScale.Uncapped
