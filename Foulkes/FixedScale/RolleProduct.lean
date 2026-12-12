import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace Foulkes.FixedScale
open Set
noncomputable section

/-- Estimate at the left of several distinct zeros. Iterating Rolle's
theorem retains the product of distances even at very different scales. -/
theorem rolle_product {n : ℕ} {f : ℝ → ℝ} {B M t : ℝ} (z : Fin n → ℝ)
    (hz : StrictMono z) (hB : ∀ i, z i ≤ B) (ht : t ∈ Icc 0 B) (htz : ∀ i, t < z i)
    (hroot : ∀ i, f (z i) = 0)
    (hd : ∀ j < n, ∀ x ∈ Icc (0:ℝ) B, DifferentiableAt ℝ (iteratedDeriv j f) x)
    (hM : ∀ x ∈ Icc (0:ℝ) B, |iteratedDeriv n f x| ≤ M) :
    |f t| ≤ M * ∏ i, z i := by
  induction n generalizing f t with
  | zero => simpa using hM t ht
  | succ n ih =>
    have hf (x : ℝ) (hx : x ∈ Icc 0 B) : HasDerivAt f (deriv f x) x := by
      simpa using (hd 0 (by omega) x hx).hasDerivAt
    have hc : ContinuousOn f (Icc 0 B) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    have he (i : Fin n) : ∃ x ∈ Ioo (z i.castSucc) (z i.succ), deriv f x = 0 := by
      have hsub := Icc_subset_Icc (ht.1.trans (htz i.castSucc).le) (hB i.succ)
      exact exists_hasDerivAt_eq_zero (hz (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (hc.mono hsub)
        ((hroot _).trans (hroot _).symm) (fun x hx => hf x (hsub (Ioo_subset_Icc_self hx)))
    choose y hy hroot' using he
    have hmono : StrictMono y := by
      intro i j hij
      exact (hy i).2.trans_le ((hz.monotone (show i.succ ≤ j.castSucc from hij)).trans (hy j).1.le)
    have hsub := Icc_subset_Icc ht.1 (hB 0)
    obtain ⟨u,hu,hder⟩ := exists_hasDerivAt_eq_slope f (deriv f) (htz 0) (hc.mono hsub)
      (fun x hx => hf x (hsub (Ioo_subset_Icc_self hx)))
    have huB := hsub (Ioo_subset_Icc_self hu)
    have huy (i : Fin n) : u < y i :=
      hu.2.trans_le ((hz.monotone (Fin.zero_le _)).trans (hy i).1.le)
    have hdu := ih (f:=deriv f) y hmono (fun i => (hy i).2.le.trans (hB i.succ))
      huB huy hroot' (fun j hj => by rw [← iteratedDeriv_succ']; exact hd (j+1) (by omega))
      (by rw [← iteratedDeriv_succ']; exact hM)
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM t ht)
    have hprod : ∏ i, y i ≤ ∏ i : Fin n, z i.succ :=
      Finset.prod_le_prod₀ (fun i _ => huB.1.trans (huy i).le) (fun i _ => (hy i).2.le)
    have hmul := (eq_div_iff (sub_pos.mpr (htz 0)).ne').mp hder
    rw [hroot,zero_sub] at hmul
    have heq := congrArg abs hmul
    rw [abs_mul,abs_neg,abs_of_pos (sub_pos.mpr (htz 0))] at heq
    rw [← heq,Fin.prod_univ_succ]
    calc
      _ ≤ (M * ∏ i : Fin n, z i.succ) * z 0 :=
        mul_le_mul (hdu.trans (mul_le_mul_of_nonneg_left hprod hM₀))
          (sub_le_self _ ht.1) (sub_pos.mpr (htz 0)).le
          ((abs_nonneg _).trans (hdu.trans (mul_le_mul_of_nonneg_left hprod hM₀)))
      _ = _ := by ring

theorem rolle_finset {f : ℝ → ℝ} {B M : ℝ} (s : Finset ℝ) (hB : 0 ≤ B)
    (hz : ∀ z ∈ s, 0 < z ∧ z ≤ B ∧ f z = 0)
    (hd : ∀ j < s.card, ∀ x ∈ Icc (0:ℝ) B, DifferentiableAt ℝ (iteratedDeriv j f) x)
    (hM : ∀ x ∈ Icc (0:ℝ) B, |iteratedDeriv s.card f x| ≤ M) :
    |f 0| ≤ M * ∏ z ∈ s, z := by
  let e := s.orderIsoOfFin rfl
  rw [← Finset.prod_coe_sort,← Equiv.prod_comp e.toEquiv (fun z : ↥s => z.val)]
  exact rolle_product (fun i => (e i).val) (fun _ _ h => e.strictMono h)
    (fun i => (hz _ (e i).property).2.1) ⟨le_rfl,hB⟩
    (fun i => (hz _ (e i).property).1) (fun i => (hz _ (e i).property).2.2) hd hM

end
end Foulkes.FixedScale
