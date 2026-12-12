import Foulkes.Transition.ActiveShell.Moments

namespace Foulkes.FixedScale.Transition.ActiveShell

open Finset Real Spatial Walls
open LargeBox.Saddle (chord norm_chord chord_bound)
noncomputable section

variable {k a b : ℕ} {v : Fin (k+1) → ℝ} {p : Fin (k+1) → ℂ} {u δ : ℝ}

private theorem complex_linear_re (u : ℝ) (p : Fin (k+1) → ℂ) (α : Spatial.Atom (k+1) b) :
    (u + ∑ i, (part α i:ℂ)*p i).re = logAt α u (fun i => (p i).re) := by
  simp [logAt,Complex.mul_re,Complex.re_sum]

private theorem complex_linear_im (u : ℝ) (p : Fin (k+1) → ℂ) (α : Spatial.Atom (k+1) b) :
    (u + ∑ i, (part α i:ℂ)*p i).im = ∑ i, (part α i:ℝ)*(p i).im := by
  simp [Complex.mul_im,Complex.im_sum]

private theorem disk_im_le (hp : p ∈ disk v (slack v) δ) (i : Fin (k+1)) :
    |(p i).im| ≤ δ*slack v i := by
  simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
    (Complex.abs_im_le_norm (p i-(v i:ℂ))).trans (hp i)

private theorem shell_norm_budget (hv : ∀ i, v i < 0) (hδ : δ ≤ 1/4)
    (hp : p ∈ disk v (slack v) δ) (α : Spatial.Atom (k+1) b) :
    ‖deformed u p α‖ ≤ exp u ∧ ‖deformed u p α‖ ≤ exp (logAt α u (inflate v)) := by
  rw [deformed,Complex.norm_exp,complex_linear_re,exp_le_exp,exp_le_exp]
  constructor
  · unfold logAt
    exact add_le_of_nonpos_right (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (disk_re_neg hv hδ hp i).le)
  · unfold logAt
    apply add_le_add_right
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := disk_re_le hp i
    unfold inflate
    linarith only [h,mul_le_mul_of_nonneg_right hδ (slack_pos hv i).le,
      slack_pos hv i]

private theorem singleton_norm_budget (hv : ∀ i, v i < 0) (hδ : δ ≤ 1/4)
    (hp : p ∈ disk v (slack v) δ) (i : Fin (k+1)) :
    ‖Complex.exp (u+p i)‖ ≤ exp u ∧
    ‖Complex.exp (u+p i)‖ ≤ exp (u+inflate v i) := by
  rw [Complex.norm_exp,Complex.add_re,Complex.ofReal_re,exp_le_exp,exp_le_exp]
  refine ⟨add_le_of_nonpos_right (disk_re_neg hv hδ hp i).le,?_⟩
  have h := disk_re_le hp i
  unfold inflate
  linarith only [h,mul_le_mul_of_nonneg_right hδ (slack_pos hv i).le,slack_pos hv i]

def shellWeight (v : Fin (k+1) → ℝ) (b : ℕ) (i : Fin (k+1)) : ℝ :=
  Fin.cases (b:ℝ) (fun j => tailRatio v j/(1-tailRatio v j)) i

def countMoment (v : Fin (k+1) → ℝ) (a b : ℕ) (u : ℝ) : ℝ :=
  exp u + (∑ i, exp (u+inflate v i)) + shellMass (inflate v) a b u

def letterMoment (v : Fin (k+1) → ℝ) (a b : ℕ) (u : ℝ) (i : Fin (k+1)) : ℝ :=
  exp (u+inflate v i) + shellMass (inflate v) a b u*shellWeight (inflate v) b i

theorem letterMoment_nonneg (hr : ∀ i, tailRatio (inflate v) i < 1) (i : Fin (k+1)) :
    0 ≤ letterMoment v a b u i := by
  have ht (j : Fin k) : 0 ≤ tailRatio (inflate v) j := by unfold tailRatio; positivity
  have hvol : 0 ≤ tailVolume (inflate v) :=
    prod_nonneg fun j _ => inv_nonneg.mpr (sub_nonneg.mpr (hr j).le)
  have hm : 0 ≤ shellMass (inflate v) a b u := by unfold shellMass; positivity
  unfold letterMoment shellWeight
  cases i using Fin.cases
  · exact add_nonneg (exp_pos _).le (mul_nonneg hm (Nat.cast_nonneg _))
  · exact add_nonneg (exp_pos _).le (mul_nonneg hm (div_nonneg (ht _) (sub_nonneg.mpr (hr _).le)))

theorem countMoment_nonneg (hr : ∀ i, tailRatio (inflate v) i < 1) :
    0 ≤ countMoment v a b u := by
  have hvol : 0 ≤ tailVolume (inflate v) :=
    prod_nonneg fun j _ => inv_nonneg.mpr (sub_nonneg.mpr (hr j).le)
  unfold countMoment shellMass
  positivity

private theorem letter_moment_le (hv : ∀ i, v i < 0)
    (hr : ∀ i, tailRatio (inflate v) i < 1) (i : Fin (k+1)) :
    (∑ α ∈ added (k+1) a b, exp (logAt α u (inflate v)) * (part α i:ℝ)) ≤
      shellMass (inflate v) a b u*shellWeight (inflate v) b i := by
  cases i using Fin.cases
  · exact shell_first_zero_le (inflate_neg hv) hr a b
  · exact shell_first_tail_le (inflate_neg hv) hr a b _

private def indices (k a b : ℕ) :
    Finset ((Unit ⊕ Unit) ⊕ (Fin (k+1) ⊕ Spatial.Atom (k+1) b)) :=
  (univ.disjSum univ).disjSum (univ.disjSum (added (k+1) a b))

private def factors (a b : ℕ) (u ψ : ℝ) (φ : Fin (k+1) → ℝ) (p : Fin (k+1) → ℂ) :
    (Unit ⊕ Unit) ⊕ (Fin (k+1) ⊕ Spatial.Atom (k+1) b) → ℂ :=
  Sum.elim (Sum.elim (fun _ => chord ((b-a:ℕ)*ψ)) (fun _ => ratio (Complex.exp u) ψ))
    (Sum.elim (fun i => ratio (Complex.exp (u+p i)) (ψ+φ i))
      (fun α => ratio (deformed u p α) (logAt α ψ φ)))

private theorem insertion_eq_prod (a b : ℕ) (u ψ : ℝ) (φ : Fin (k+1) → ℝ) (p : Fin (k+1) → ℂ) :
    insertion a b u ψ φ p = ∏ i ∈ indices k a b, factors a b u ψ φ p i := by
  simp [insertion,singletons,shell,indices,factors,prod_disjSum,mul_assoc]

private theorem ratio_phase_error {q : ℂ} {u ψ T : ℝ} (hu : u < 0)
    (hq : ‖q‖ ≤ exp u) (hT : ‖q‖ ≤ T) :
    ‖ratio q ψ-1‖ ≤ 2/(1-exp u)*T*|ψ| := by
  have hs := sub_pos.mpr (exp_lt_one_iff.mpr hu)
  have hq' := hq.trans_lt (exp_lt_one_iff.mpr hu)
  refine (ratio_sub_one hq' ψ).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left (by positivity) hs (sub_le_sub_left hq 1)).trans
    (div_le_div_of_nonneg_right (by gcongr) hs.le)

private theorem abs_logAt_le (α : Spatial.Atom (k+1) b) (ψ : ℝ) (φ : Fin (k+1) → ℝ) :
    |logAt α ψ φ| ≤ |ψ| + ∑ i, (part α i:ℝ)*|φ i| := by
  unfold logAt
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]

private theorem shell_weighted_sum (hv : ∀ i, v i < 0)
    (hr : ∀ i, tailRatio (inflate v) i < 1) {c : ℝ} (hc : 0 ≤ c)
    (η : Fin (k+1) → ℝ) (hη : ∀ i, 0 ≤ η i) :
    (∑ α ∈ added (k+1) a b, exp (logAt α u (inflate v))*(c+∑ i, (part α i:ℝ)*η i)) ≤
      shellMass (inflate v) a b u*c +
        ∑ i, shellMass (inflate v) a b u*shellWeight (inflate v) b i*η i := by
  simp only [mul_add,sum_add_distrib,← sum_mul, mul_sum]
  rw [sum_comm (s:=added (k+1) a b) (t:=univ)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (shell_mass_le (inflate_neg hv) hr a b) hc
  · apply sum_le_sum
    intro i _
    simp_rw [← mul_assoc,← sum_mul]
    exact mul_le_mul_of_nonneg_right (letter_moment_le hv hr i) (hη i)

def phaseBudget (v : Fin (k+1) → ℝ) (a b : ℕ) (u ψ : ℝ) (φ : Fin (k+1) → ℝ) : ℝ :=
  2*((b-a:ℕ):ℝ)*|ψ| + (2/(1-exp u)) *
    (countMoment v a b u*|ψ| + ∑ i, letterMoment v a b u i*|φ i|)

def deformationBudget (v : Fin (k+1) → ℝ) (a b : ℕ) (u : ℝ) : ℝ :=
  (2/(1-exp u)) * ∑ i, letterMoment v a b u i*slack v i

private theorem sum_phase_error (hv : ∀ i, v i < 0) (hu : u < 0) (hδ : δ ≤ 1/4)
    (hp : p ∈ disk v (slack v) δ) (hr : ∀ i, tailRatio (inflate v) i < 1)
    (ψ : ℝ) (φ : Fin (k+1) → ℝ) :
    (∑ i ∈ indices k a b, ‖factors a b u ψ φ p i-1‖) ≤ phaseBudget v a b u ψ φ := by
  have hconst : 0 ≤ 2/(1-exp u) := div_nonneg (by norm_num) (sub_pos.mpr (exp_lt_one_iff.mpr hu)).le
  have hE : ‖Complex.exp (u:ℂ)‖ = exp u := by simp [Complex.norm_exp]
  have h₁ (i : Fin (k+1)) :
      ‖ratio (Complex.exp (u+p i)) (ψ+φ i)-1‖ ≤
        2/(1-exp u)*exp (u+inflate v i)*(|ψ|+|φ i|) :=
    (ratio_phase_error hu (singleton_norm_budget hv hδ hp i).1
      (singleton_norm_budget hv hδ hp i).2).trans
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
  have h₂ (α : Spatial.Atom (k+1) b) :
      ‖ratio (deformed u p α) (logAt α ψ φ)-1‖ ≤
        2/(1-exp u)*exp (logAt α u (inflate v))*(|ψ|+∑ i, (part α i:ℝ)*|φ i|) :=
    (ratio_phase_error hu (shell_norm_budget hv hδ hp α).1
      (shell_norm_budget hv hδ hp α).2).trans
      (mul_le_mul_of_nonneg_left (abs_logAt_le α ψ φ) (by positivity))
  simp only [indices,factors,sum_disjSum,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  have hshift : ‖chord ((b-a:ℕ)*ψ)-1‖ ≤ 2*((b-a:ℕ):ℝ)*|ψ| := by
    refine (chord_bound _).trans_eq ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    ring
  refine (add_le_add (add_le_add hshift (ratio_phase_error hu hE.le hE.le))
    (add_le_add (sum_le_sum fun i _ => h₁ i) (sum_le_sum fun α _ => h₂ α))).trans ?_
  simp only [mul_assoc (2/(1-exp u)),← mul_sum]
  have hs := mul_le_mul_of_nonneg_left
    (shell_weighted_sum (a:=a) (b:=b) (u:=u) hv hr (abs_nonneg ψ) (fun i => |φ i|)
      (fun _ => abs_nonneg _)) hconst
  refine (add_le_add_right (add_le_add_right hs _) _).trans_eq ?_
  simp only [phaseBudget,countMoment,letterMoment,mul_add,add_mul,sum_add_distrib,
    ← sum_mul]
  ring

private theorem ratio_deformation_error {z : ℂ} {u T I : ℝ} (hu : u < 0)
    (hq : exp z.re ≤ exp u) (hT : exp z.re ≤ T) (hI : |z.im| ≤ I) (θ : ℝ) :
    ‖ratio (Complex.exp z) θ‖ ≤ exp ((2/(1-exp u))*T*I) := by
  have hz : z.re < 0 := (exp_lt_one_iff.mp (hq.trans_lt (exp_lt_one_iff.mpr hu)))
  apply (norm_ratio_exp hz θ).trans
  apply exp_le_exp.mpr
  have hs := sub_pos.mpr (exp_lt_one_iff.mpr hu)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_left (by positivity) hs (sub_le_sub_left hq 1)).trans ?_
  have : 0 ≤ T := (exp_pos z.re).le.trans hT
  gcongr

private theorem norm_insertion_le (hv : ∀ i, v i < 0) (hu : u < 0)
    (hδ : δ ≤ 1/4) (hδ₀ : 0 ≤ δ) (hp : p ∈ disk v (slack v) δ)
    (hr : ∀ i, tailRatio (inflate v) i < 1) (ψ : ℝ) (φ : Fin (k+1) → ℝ) :
    ‖insertion a b u ψ φ p‖ ≤ exp (δ*deformationBudget v a b u) := by
  have hconst : 0 ≤ 2/(1-exp u) := div_nonneg (by norm_num) (sub_pos.mpr (exp_lt_one_iff.mpr hu)).le
  let cost : (Unit ⊕ Unit) ⊕ (Fin (k+1) ⊕ Spatial.Atom (k+1) b) → ℝ :=
    Sum.elim (fun _ => 0) (Sum.elim
      (fun i => 2/(1-exp u)*exp (u+inflate v i)*(δ*slack v i))
      (fun α => 2/(1-exp u)*exp (logAt α u (inflate v))*(δ*distance v α)))
  rw [insertion_eq_prod]
  refine (norm_prod_le_exp_sum _ _ cost ?_).trans (exp_le_exp.mpr ?_)
  · intro i _
    rcases i with ( (_ | _) | (i | α))
    · simp [cost,factors]
    · simp only [cost,factors,Sum.elim_inl,exp_zero]
      have h := ratio_deformation_error (z:=(u:ℂ)) hu le_rfl le_rfl
        (I:=0) (by simp) ψ
      simpa using h
    · simp only [cost,factors,Sum.elim_inr,Sum.elim_inl]
      obtain ⟨h₁,h₂⟩ := singleton_norm_budget (u:=u) hv hδ hp i
      rw [Complex.norm_exp] at h₁ h₂
      exact ratio_deformation_error hu h₁ h₂ (by simpa using disk_im_le hp i) _
    · simp only [cost,factors,Sum.elim_inr]
      obtain ⟨h₁,h₂⟩ := shell_norm_budget hv hδ hp α
      unfold deformed at h₁ h₂ ⊢
      rw [Complex.norm_exp] at h₁ h₂
      refine ratio_deformation_error hu h₁ h₂ ?_ _
      rw [complex_linear_im, distance,mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm δ]
      exact mul_le_mul_of_nonneg_left (disk_im_le hp j) (Nat.cast_nonneg _)
  · simp only [indices,cost,sum_disjSum,Sum.elim_inl,Sum.elim_inr,
      sum_const_zero,zero_add]
    have hs := shell_weighted_sum (a:=a) (b:=b) (u:=u)
      hv hr (c:=0) le_rfl (slack v) (fun i => (slack_pos hv i).le)
    simp only [zero_add,mul_zero] at hs
    simp_rw [show ∀ x y : ℝ, 2/(1-exp u)*x*(δ*y) = δ*(2/(1-exp u))*(x*y)
      from fun x y => by ring, ← mul_sum, ← mul_add]
    unfold deformationBudget letterMoment
    apply (le_of_eq (mul_assoc _ _ _)).trans
    apply mul_le_mul_of_nonneg_left _ hδ₀
    apply mul_le_mul_of_nonneg_left _ hconst
    simp only [add_mul,sum_add_distrib]
    exact add_le_add_right hs _

theorem insertion_norm_le_exp_one (hv : ∀ i, v i < 0) (hu : u < 0)
    (hδ : δ ≤ 1/4) (hδ₀ : 0 ≤ δ) (hp : p ∈ disk v (slack v) δ)
    (hr : ∀ i, tailRatio (inflate v) i < 1) (ψ : ℝ) (φ : Fin (k+1) → ℝ)
    {A B H : ℝ} (hH : 0 < H) (hAB : A*B ≤ 1)
    (hA : phaseBudget v a b u ψ φ ≤ A*H) (hB : δ*deformationBudget v a b u ≤ B/H) :
    ‖insertion a b u ψ φ p‖ ≤ exp 1 := by
  by_cases hs : A*H ≤ 1
  · rw [insertion_eq_prod]
    refine (norm_prod_le_exp_sum _ _ (fun i => ‖factors a b u ψ φ p i-1‖) ?_).trans
      (exp_le_exp.mpr ((sum_phase_error hv hu hδ hp hr ψ φ).trans (hA.trans hs)))
    intro i _
    exact (by simpa only [norm_one] using norm_le_norm_sub_add (factors a b u ψ φ p i) 1
      : ‖factors a b u ψ φ p i‖ ≤ ‖factors a b u ψ φ p i-1‖+1).trans (add_one_le_exp _)
  · have hBA : B/H ≤ 1 := by
      apply (div_le_one hH).mpr
      have hpos := pos_of_mul_pos_left (zero_lt_one.trans (lt_of_not_ge hs)) hH.le
      exact le_of_mul_le_mul_left (hAB.trans (lt_of_not_ge hs).le) hpos
    exact (norm_insertion_le hv hu hδ hδ₀ hp hr ψ φ).trans (exp_le_exp.mpr (hB.trans hBA))

theorem insertion_error (hv : ∀ i, v i < 0) (hu : u < 0) (hδ : δ ≤ 1/4) (hδ₀ : 0 ≤ δ)
    (hp : p ∈ disk v (slack v) δ) (hr : ∀ i, tailRatio (inflate v) i < 1)
    (ψ : ℝ) (φ : Fin (k+1) → ℝ) {A B H : ℝ} (hH : 0 < H)
    (hAB : A*B ≤ 1) (hA : phaseBudget v a b u ψ φ ≤ A*H)
    (hB : δ*deformationBudget v a b u ≤ B/H) :
    ‖insertion a b u ψ φ p-1‖ ≤ (exp 1+1)*(A*H) := by
  rw [insertion_eq_prod]
  apply norm_prod_sub_one_of_dual _ _ hH hAB ((sum_phase_error hv hu hδ hp hr ψ φ).trans hA)
  rw [← insertion_eq_prod]
  exact (norm_insertion_le hv hu hδ hδ₀ hp hr ψ φ).trans (exp_le_exp.mpr hB)

end
end Foulkes.FixedScale.Transition.ActiveShell
