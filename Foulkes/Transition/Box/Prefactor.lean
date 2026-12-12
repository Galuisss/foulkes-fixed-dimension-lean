import Foulkes.Transition.Box.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Foulkes.FixedScale.Transition.Box
open Finset Real
noncomputable section

theorem abs_log_sub_le_of_lower {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |log x-log y| ≤ |x-y|/c := by
  have bound {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) :
      log x-log y ≤ |x-y|/c := by
    have hx' := hc.trans_le hx
    have hy' := hc.trans_le hy
    have h := log_le_sub_one_of_pos (div_pos hx' hy')
    rw [log_div hx'.ne' hy'.ne',show x/y-1 = (x-y)/y by rw [sub_div,div_self hy'.ne']] at h
    exact h.trans ((div_le_div_of_nonneg_right (le_abs_self _) hy'.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hc hy))
  refine abs_le.mpr ⟨?_,bound hx hy⟩
  have h := bound hy hx
  rw [abs_sub_comm y x] at h
  linarith only [h]

theorem abs_product_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M)
    (hfg : ∀ i ∈ s, |f i-g i| ≤ ε) :
    |(∏ i ∈ s, f i)-(∏ i ∈ s, g i)| ≤ (s.card:ℝ)*M^s.card*ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfm : |∏ j ∈ s, f j| ≤ M^s.card := by
      rw [abs_prod,← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => hf j (mem_insert_of_mem hj)
    have h₁ : |(f i-g i)*(∏ j ∈ s, f j)| ≤ ε*M^s.card := by
      rw [abs_mul]
      exact mul_le_mul (hfg i (mem_insert_self _ _)) hfm (abs_nonneg _) hε
    have h₂ : |g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j))| ≤ M*((s.card:ℝ)*M^s.card*ε) := by
      rw [abs_mul]
      exact mul_le_mul (hg i (mem_insert_self _ _))
        (ih (fun j hj => hf j (mem_insert_of_mem hj)) (fun j hj => hg j (mem_insert_of_mem hj))
          (fun j hj => hfg j (mem_insert_of_mem hj))) (abs_nonneg _) (zero_le_one.trans hM)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,
      show f i*(∏ j ∈ s, f j)-g i*(∏ j ∈ s, g j) =
        (f i-g i)*(∏ j ∈ s, f j)+g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hu := le_mul_of_one_le_right
      (mul_nonneg hε (pow_nonneg (zero_le_one.trans hM) s.card)) hM
    rw [Nat.cast_succ,pow_succ]
    linarith only [hu]

def determinantVariationConstant (m : ℕ) (M : ℝ) : ℝ :=
  (m.factorial:ℝ)*m*M^m

theorem abs_det_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (hAB : ∀ i j, |A i j-B i j| ≤ ε) :
    |A.det-B.det| ≤ determinantVariationConstant (Fintype.card ι) M*ε := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hσ (σ : Equiv.Perm ι) : |(Equiv.Perm.sign σ:ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, (Fintype.card ι:ℝ)*M^(Fintype.card ι)*ε := by
      apply sum_le_sum
      intro σ _
      rw [← mul_sub,abs_mul,hσ,one_mul]
      simpa only [card_univ] using abs_product_sub_le (univ : Finset ι)
        (fun i => A (σ i) i) (fun i => B (σ i) i) hM hε
        (fun i _ => hA (σ i) i) (fun i _ => hB (σ i) i) (fun i _ => hAB (σ i) i)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm]
      unfold determinantVariationConstant
      ring

theorem log_det_variation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {M ε c : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) (hc : 0 < c)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (hAB : ∀ i j, |A i j-B i j| ≤ ε)
    (hdetA : c ≤ A.det) (hdetB : c ≤ B.det) :
    |log A.det-log B.det| ≤ determinantVariationConstant (Fintype.card ι) M * (ε/c) := by
  rw [← mul_div_assoc]
  exact (abs_log_sub_le_of_lower hc hdetA hdetB).trans
    (div_le_div_of_nonneg_right (abs_det_sub_le A B hM hε hA hB hAB) hc.le)

/-- The degree-dependent part of the Gaussian prefactor. The Weyl
factor may already have been divided by the gaps within row groups. -/
def logPrefactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (J : Matrix ι ι ℝ) (C W : ℝ) : ℝ :=
  (m:ℝ)*log C + log W - log J.det/2

theorem logPrefactor_variation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (A B : Matrix ι ι ℝ) {M ε η C C' c W W' w : ℝ}
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hc : 0 < c) (hw : 0 < w)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (hAB : ∀ i j, |A i j-B i j| ≤ ε)
    (hdetA : η ≤ A.det) (hdetB : η ≤ B.det) (hC : c ≤ C) (hC' : c ≤ C')
    (hW : w ≤ W) (hW' : w ≤ W') :
    |logPrefactor m A C W-logPrefactor m B C' W'| ≤
      (m:ℝ)*(|C-C'|/c) + |W-W'|/w +
        determinantVariationConstant (Fintype.card ι) M*(ε/η)/2 := by
  rw [logPrefactor,logPrefactor,sub_sub_sub_comm,add_sub_add_comm,← mul_sub,← sub_div]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
    exact mul_le_mul_of_nonneg_left (abs_log_sub_le_of_lower hc hC hC') (Nat.cast_nonneg _)
  · exact abs_log_sub_le_of_lower hw hW hW'
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (log_det_variation A B hM hε hη hA hB hAB hdetA hdetB) (by norm_num)

end
end Foulkes.FixedScale.Transition.Box
