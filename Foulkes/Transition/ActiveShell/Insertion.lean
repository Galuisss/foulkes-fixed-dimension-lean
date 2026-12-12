import Foulkes.Transition.ActiveShell.Product

namespace Foulkes.FixedScale.Transition.ActiveShell

open Finset Real Spatial Walls
open LargeBox.Saddle (chord norm_chord)

noncomputable section

variable {k a b : ℕ} {u δ : ℝ} {v : Fin k → ℝ} {p : Fin k → ℂ}

def degree (α : Spatial.Atom k b) := ∑ i, part α i

/-- The newly admitted part sizes in a change of cap from a to b. -/
def added (k a b : ℕ) : Finset (Spatial.Atom k b) :=
  univ.filter (fun α => a < degree α)

@[simp] theorem mem_added (α : Spatial.Atom k b) : α ∈ added k a b ↔ a < degree α := by
  simp [added]

def singletons (u ψ : ℝ) (φ : Fin k → ℝ) (p : Fin k → ℂ) : ℂ :=
  ∏ i, ratio (Complex.exp (u+p i)) (ψ+φ i)

def shell (a b : ℕ) (u ψ : ℝ) (φ : Fin k → ℝ) (p : Fin k → ℂ) : ℂ :=
  ∏ α ∈ added k a b, ratio (deformed u p α) (logAt α ψ φ)

/-- The count correction for the empty part, the singleton parts, the
added shells, and the change of extracted count. -/
def insertion (a b : ℕ) (u ψ : ℝ) (φ : Fin k → ℝ) (p : Fin k → ℂ) : ℂ :=
  chord ((b-a:ℕ)*ψ) * ratio (Complex.exp u) ψ * singletons u ψ φ p * shell a b u ψ φ p

theorem disk_re_le (hp : p ∈ disk v (slack v) δ) (i : Fin k) :
    (p i).re ≤ v i + δ*slack v i := by
  have hi := (Complex.re_le_norm (p i-(v i:ℂ))).trans (hp i)
  simp only [Complex.sub_re,Complex.ofReal_re] at hi
  linarith

theorem disk_re_neg (hv : ∀ i, v i < 0) (hδ : δ ≤ 1/4)
    (hp : p ∈ disk v (slack v) δ) (i : Fin k) : (p i).re < 0 := by
  linarith only [disk_re_le hp i, mul_le_mul_of_nonneg_right hδ (slack_pos hv i).le,
    slack_le v i, hv i]

private theorem differentiableAt_prod {ι : Type*} (S : Finset ι)
    (f : ι → (Fin k → ℂ) → ℂ) (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) p) :
    DifferentiableAt ℂ (fun x => ∏ i ∈ S, f i x) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self i S)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem insertion_differentiableAt (hu : u < 0) (hv : ∀ i, v i < 0) (hδ : δ ≤ 1/4)
    (hp : p ∈ disk v (slack v) δ) (a b : ℕ) (ψ : ℝ) (φ : Fin k → ℝ) :
    DifferentiableAt ℂ (insertion a b u ψ φ) p := by
  have hr (q : (Fin k → ℂ) → ℂ) (θ : ℝ) (hq : DifferentiableAt ℂ q p)
      (hs : ‖q p‖ < 1) : DifferentiableAt ℂ (fun z => ratio (q z) θ) p := by
    simp only [ratio,div_eq_mul_inv]
    exact (hq.const_sub 1).mul (((hq.mul_const _).const_sub 1).inv (denom_ne_zero hs θ))
  have hsingle : DifferentiableAt ℂ (singletons u ψ φ) p := by
    unfold singletons
    apply differentiableAt_prod
    intro i _
    apply hr
    · fun_prop
    · rw [Complex.norm_exp,Complex.add_re,Complex.ofReal_re,exp_lt_one_iff]
      exact add_neg hu (disk_re_neg hv hδ hp i)
  have hshell : DifferentiableAt ℂ (shell a b u ψ φ) p := by
    unfold shell
    apply differentiableAt_prod
    intro α hα
    apply hr
    · unfold deformed
      fun_prop
    · exact deformed_norm hu.le hv hδ hp α (by
        have := (mem_added α).mp hα
        unfold degree at this
        omega)
  exact ((differentiableAt_const _).mul hsingle).mul hshell

theorem insertion_continuous (hu : u < 0) (hp : ∀ i, (p i).re < 0) (a b : ℕ) :
    Continuous (fun θ : ℝ × (Fin k → ℝ) => insertion a b u θ.1 θ.2 p) := by
  have hr (q : ℂ) (θ : ℝ × (Fin k → ℝ) → ℝ) (hq : ‖q‖ < 1) (hc : Continuous θ) :
      Continuous (fun t => ratio q (θ t)) := by
    unfold ratio chord
    apply continuous_const.div
    · fun_prop
    · exact fun t => denom_ne_zero hq (θ t)
  unfold insertion
  have hc : Continuous (fun t : ℝ × (Fin k → ℝ) => chord ((b-a:ℕ)*t.1)) := by
    unfold chord
    fun_prop
  have h₀ : ‖Complex.exp (u:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using exp_lt_one_iff.mpr hu
  apply ((hc.mul (hr _ _ h₀ continuous_fst)).mul ?_).mul
  · apply continuous_finsetProd
    intro α hα
    apply hr
    · rw [deformed,Complex.norm_exp,exp_lt_one_iff]
      simp only [Complex.add_re,Complex.ofReal_re,Complex.re_sum,Complex.mul_re,
        Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
      exact add_neg_of_neg_of_nonpos hu (sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hp i).le)
    · unfold logAt
      fun_prop
  · apply continuous_finsetProd
    intro i _
    apply hr
    · rw [Complex.norm_exp,Complex.add_re,Complex.ofReal_re,exp_lt_one_iff]
      exact add_neg hu (hp i)
    · fun_prop

theorem insertion_comp_perm (σ : Equiv.Perm (Fin k)) (a b : ℕ) (u ψ : ℝ)
    (φ : Fin k → ℝ) (p : Fin k → ℂ) :
    insertion a b u ψ (φ ∘ σ) (p ∘ σ) = insertion a b u ψ φ p := by
  unfold insertion singletons shell
  rw [show (∏ i, ratio (Complex.exp (u+(p ∘ σ) i)) (ψ+(φ ∘ σ) i)) =
    ∏ i, ratio (Complex.exp (u+p i)) (ψ+φ i) from
    Equiv.prod_comp σ (fun i => ratio (Complex.exp (u+p i)) (ψ+φ i))]
  congr 1
  simp only [added,prod_filter]
  symm
  apply Fintype.prod_equiv (relabel b σ)
  intro α
  have he : deformed u (p ∘ σ) (relabel b σ α) = deformed u p α := by
    rw [deformed,part_relabel,deformed]
    exact congrArg (fun x : ℂ => Complex.exp (u+x)) (Equiv.sum_comp σ
      (fun i => (part α i:ℂ)*p i))
  rw [log_relabel,he,degree,degree,part_relabel]
  simp only [Function.comp_apply,Equiv.sum_comp]

end
end Foulkes.FixedScale.Transition.ActiveShell
