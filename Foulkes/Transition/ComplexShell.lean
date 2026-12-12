import Foulkes.Transition.ComplexAxis
import Foulkes.Transition.ComplexCount

namespace Foulkes.FixedScale.Transition

open Finset Real Foulkes.Finite
open scoped Classical BigOperators
noncomputable section

private abbrev ColoredDegree (r h : ℕ) :=
  {α : InnerWeights (r+2) h // ∃ i : Fin (r+1), 0 < α.val i.succ}

private def positiveColorSigma (r d : ℕ) :
    PositiveAlphabet r d ≃ (Σ h : Fin (d+1), ColoredDegree r h.val) where
  toFun i := ⟨i.val.1,⟨i.val.2,i.property⟩⟩
  invFun i := ⟨⟨i.1,i.2.val⟩,i.2.property⟩
  left_inv i := by cases i; rfl
  right_inv i := by cases i; rfl

private def coloredDegreeEquiv (r h : ℕ) :
    ColoredDegree r h ≃ {f // f ∈ colorShell (Fin (r+1)) h} where
  toFun α := by
    let f (i : Fin (r+1)) := α.val.val i.succ
    have hsum := (mem_piAntidiag.mp α.val.property).1
    rw [Fin.sum_univ_succ] at hsum
    refine ⟨f,(mem_colorShell f h).mpr ⟨?_,by dsimp [f]; omega⟩⟩
    obtain ⟨i,hi⟩ := α.property
    intro he
    exact hi.ne' (congrFun he i)
  invFun f := by
    have hf := (mem_colorShell f.val h).mp f.property
    refine ⟨⟨Fin.cons (h-∑ i, f.val i) f.val,mem_piAntidiag.mpr ⟨?_,by simp⟩⟩,?_⟩
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ]
      omega
    · obtain ⟨i,hi⟩ : ∃ i, 0 < f.val i := by
        by_contra! h
        exact hf.1 (funext fun i => Nat.eq_zero_of_le_zero (h i))
      exact ⟨i,hi⟩
  left_inv α := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
        have hsum := (mem_piAntidiag.mp α.val.property).1
        rw [Fin.sum_univ_succ] at hsum
        change h-(∑ i : Fin (r+1), α.val.val i.succ) = α.val.val 0
        omega
    | succ i => rfl
  right_inv f := by apply Subtype.ext; rfl

/-- Complex logarithm of the positive-color count product. -/
def complexPositiveCountPressure {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℂ) (z : ℂ) : ℂ :=
  ∑ i : PositiveAlphabet r d, -Complex.log (1-z*positiveWeight u i)

def complexColoredDegree {r : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ) (h : ℕ) : ℂ :=
  ∑ α : ColoredDegree r h, -Complex.log (1-z*∏ i, u i^α.val.val i)

theorem complexPositiveCountPressure_increment {r a b : ℕ} (hab : a ≤ b)
    (u : Fin (r+2) → ℂ) (z : ℂ) :
    complexPositiveCountPressure b u z-complexPositiveCountPressure a u z =
      ∑ h ∈ Ico (a+1) (b+1), complexColoredDegree u z h := by
  have h (d : ℕ) : complexPositiveCountPressure d u z =
      ∑ h ∈ range (d+1), complexColoredDegree u z h := by
    unfold complexPositiveCountPressure
    rw [Fintype.sum_equiv (positiveColorSigma r d) _ (fun i =>
      -Complex.log (1-z*∏ j, u j^i.2.val.val j))]
    · rw [Fintype.sum_sigma]
      exact Fin.sum_univ_eq_sum_range (complexColoredDegree u z) (d+1)
    · intro i
      rfl
  rw [h,h,sum_Ico_eq_sub _ (Nat.succ_le_succ hab)]

private theorem coloredDegree_norm_bound {r h : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (hx : 0 < ‖u 0‖) (hq : ∀ i : Fin (r+1), ‖u i.succ‖/‖u 0‖ < 1)
    (hsmall : ‖z‖*‖u 0‖^h ≤ 1/2) :
    ‖complexColoredDegree u z h‖ ≤
      (3/2)*‖z‖*‖u 0‖^h * ((∏ i : Fin (r+1), (1-‖u i.succ‖/‖u 0‖)⁻¹)-1) := by
  let x := ‖u 0‖
  let q (i : Fin (r+1)) := ‖u i.succ‖/x
  have hq₀ i : 0 ≤ q i := div_nonneg (norm_nonneg _) hx.le
  unfold complexColoredDegree
  refine (norm_sum_le _ _).trans ?_
  rw [Fintype.sum_equiv (coloredDegreeEquiv r h) _ (fun f =>
    ‖Complex.log (1-z*∏ i, u i^((coloredDegreeEquiv r h).symm f).val.val i)‖)]
  · calc
      _ ≤ ∑ f : {f // f ∈ colorShell (Fin (r+1)) h}, (3/2)*‖z‖*x^h*colorWeight q f.val := by
        apply sum_le_sum
        intro f hf
        let α := (coloredDegreeEquiv r h).symm f
        let w := z*∏ i, u i^α.val.val i
        have hfs := (mem_colorShell f.val h).mp f.property |>.2
        have he : ‖w‖=‖z‖*x^h*colorWeight q f.val := by
          rw [show x^h=x^(h-∑ i, f.val i)*x^(∑ i, f.val i) by
            rw [← pow_add,Nat.sub_add_cancel hfs]]
          simp only [w,norm_mul,norm_prod,norm_pow,colorWeight,q,Fin.prod_univ_succ (n:=r+1)]
          change ‖z‖*(x^(h-∑ i, f.val i)*∏ i : Fin (r+1), ‖u i.succ‖^f.val i) = _
          rw [← prod_pow_eq_pow_sum]
          have he' : (∏ i : Fin (r+1), x^f.val i) * (∏ i : Fin (r+1), (‖u i.succ‖/x)^f.val i) =
              ∏ i : Fin (r+1), ‖u i.succ‖^f.val i := by
            rw [← prod_mul_distrib]
            apply prod_congr rfl
            intro i _
            rw [← mul_pow,mul_comm x,div_mul_cancel₀ _ hx.ne']
          rw [mul_assoc ‖z‖,mul_assoc (x^(h-∑ i, f.val i)),he']
        have hw : ‖w‖ ≤ 1/2 := by
          rw [he]
          exact (mul_le_of_le_one_right (by positivity)
            (colorWeight_le_one q hq₀ (fun i => (hq i).le) f.val)).trans hsmall
        have h := Complex.norm_log_one_add_half_le_self (z:=-w) (by rwa [norm_neg])
        rw [← sub_eq_add_neg,norm_neg,he] at h
        simpa only [w,α,mul_assoc] using h
      _ = ∑ f ∈ colorShell (Fin (r+1)) h, (3/2)*‖z‖*x^h*colorWeight q f := by
        refine sum_bij (fun f _ => f.val) (fun f _ => f.property) ?_ ?_ (fun _ _ => rfl)
        · intro f _ g _ hfg
          exact Subtype.ext hfg
        · intro f hf
          exact ⟨⟨f,hf⟩,mem_univ _,rfl⟩
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (colorWeight_partial_sum_bound q hq₀ hq h) (by positivity)
  · intro i
    rw [Equiv.symm_apply_apply,norm_neg]

/-- The complex positive-color insertion has a width-gap preserving
geometric bound on arbitrary spatial and count phases. -/
theorem complexPositiveCountPressure_increment_norm_le {r a b : ℕ} (hab : a ≤ b)
    (u : Fin (r+2) → ℂ) (z : ℂ)
    (hx : 0 < ‖u 0‖) (hx' : ‖u 0‖ < 1) (hq : ∀ i : Fin (r+1), ‖u i.succ‖/‖u 0‖ < 1)
    (hsmall : ‖z‖*‖u 0‖^(a+1) ≤ 1/2) :
    ‖complexPositiveCountPressure b u z-complexPositiveCountPressure a u z‖ ≤
      (3/2)*‖z‖*‖u 0‖^(a+1)*(1-‖u 0‖^(b-a))/(1-‖u 0‖) *
        ((∏ i : Fin (r+1), (1-‖u i.succ‖/‖u 0‖)⁻¹)-1) := by
  rw [complexPositiveCountPressure_increment hab]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ Ico (a+1) (b+1), (3/2)*‖z‖*‖u 0‖^h *
        ((∏ i : Fin (r+1), (1-‖u i.succ‖/‖u 0‖)⁻¹)-1) := by
      apply sum_le_sum
      intro h hh
      exact coloredDegree_norm_bound u z hx hq
        ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx'.le (mem_Ico.mp hh).1)
          (norm_nonneg _)).trans hsmall)
    _ = _ := by
      rw [← sum_mul,← mul_sum,geometric_shell_sum hx'.ne hab]
      ring

/-- The exact insertion on the joint spatial and count contours. -/
def complexCountInsertion {r : ℕ} (a b : ℕ) (p : ℂ) (y : Fin (r+2) → ℂ) (z : ℂ)
    (s : ℝ) (u : ℂ) : ℂ :=
  axisLogComplex p a b s u-axisLogComplex p b a s u -
    (complexPositiveCountPressure b y z-complexPositiveCountPressure a y z)

/-- The combined logarithmic insertion has a Taylor remainder whose
coefficient retains the width gap on both the zero and positive colors. -/
theorem complexCountInsertion_taylor {r a b : ℕ} (hab : a ≤ b)
    (p : ℂ) (hp : p.re < 0) (y : Fin (r+2) → ℂ) (z : ℂ)
    (hy : y 0 = Complex.exp p)
    (hq : ∀ i : Fin (r+1), ‖y i.succ‖/‖y 0‖ < 1)
    (hsmallColor : ‖z‖*‖y 0‖^(a+1) ≤ 1/2)
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (hsmallAxis : exp (p.re*((a:ℝ)-s+1)+‖p‖*R) ≤ 1/2)
    {u : ℂ} (hu : ‖u‖ ≤ R/2) (k : ℕ) :
    let F := complexCountInsertion a b p y z s
    let C := (3/2)*‖z‖*‖y 0‖^(a+1)*(1-‖y 0‖^(b-a))/(1-‖y 0‖) *
        ((∏ i : Fin (r+1), (1-‖y i.succ‖/‖y 0‖)⁻¹)-1)
    let A := 3*exp (p.re*((a:ℝ)-s+1)+‖p‖*R) * (∑ i ∈ range (b-a), exp p.re^i)
    ‖F u - ∑ i ∈ range (k+1), ((i.factorial:ℂ)⁻¹*iteratedDeriv i F 0)*u^i‖ ≤
      2*(A+C)*(‖u‖/R)^(k+1) := by
  have hx : ‖y 0‖ = exp p.re := by rw [hy,Complex.norm_exp]
  have hC := complexPositiveCountPressure_increment_norm_le hab y z
    (by rw [hx]; positivity) (by rwa [hx,exp_lt_one_iff]) hq hsmallColor
  obtain ⟨hF,hB⟩ := axisLogComplex_swap_disk_bound hp hR.le hab hs hsmallAxis
  dsimp only
  apply Foulkes.PaperLib.norm_sub_taylor_sum_le_of_differentiableOn_closedBall hR
    (hF.sub (differentiableOn_const _)) _ hu k
  intro u hu
  exact (norm_sub_le _ _).trans (add_le_add (hB u (Metric.sphere_subset_closedBall hu)) hC)

end
end Foulkes.FixedScale.Transition
