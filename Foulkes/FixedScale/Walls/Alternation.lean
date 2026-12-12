import Foulkes.FixedScale.Walls.Division
import Foulkes.FixedScale.GapDirection
import Mathlib.GroupTheory.Perm.Sign

namespace Foulkes.FixedScale.Walls
open Finset Equiv Metric
open scoped Classical
noncomputable section
variable {k : ℕ}

def alternating (G : Subgroup (Perm (Fin k))) (f : (Fin k → ℂ) → ℂ) (p : Fin k → ℂ) :=
  ∑ σ : G, ((σ.val.sign:ℤ):ℂ) * f (p ∘ σ.val)

theorem alternating_zero (G : Subgroup (Perm (Fin k))) (f : (Fin k → ℂ) → ℂ)
    {p : Fin k → ℂ} {i j : Fin k} (hij : i < j) (hσ : swap i j ∈ G) (h : p i = p j) :
    alternating G f p = 0 := by
  let a : G := ⟨swap i j,hσ⟩
  have hs : p ∘ a.val = p := by
    funext u
    by_cases hi : u=i
    · subst u; simp [a,h]
    by_cases hj : u=j
    · subst u; simp [a,h]
    simp [a,swap_apply_of_ne_of_ne hi hj]
  have he : alternating G f p = -alternating G f p := by
    unfold alternating
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.mulLeft a)
    intro σ
    have he' : p ∘ (a*σ).val = p ∘ σ.val := by
      change (p ∘ a.val) ∘ σ.val = _
      rw [hs]
    have hneg : a.val.sign = -1 := Perm.sign_swap hij.ne
    change _ = -((((a*σ).val.sign:ℤ):ℂ) * f (p ∘ (a*σ).val))
    rw [he']
    simp [hneg]
  exact neg_eq_self.mp he.symm

def line (x b : Fin k → ℝ) (t : ℂ) (i : Fin k) := (x i:ℂ)+t*b i

def disk (x b : Fin k → ℝ) (δ : ℝ) : Set (Fin k → ℂ) :=
  {p | ∀ i, ‖p i-x i‖ ≤ δ*b i}

def dividedGap (x b : Fin k → ℝ) (p : Fin k × Fin k) := (x p.1-x p.2)/b p.2

theorem line_collision {x u : Fin k → ℝ} {i j : Fin k} (hu : u i < u j) :
    line x u (((x i-x j)/(u j-u i):ℝ):ℂ) i =
      line x u (((x i-x j)/(u j-u i):ℝ):ℂ) j := by
  have h₀ : (u j:ℂ) - u i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.ne')
  unfold line
  push_cast
  field_simp
  ring

/-- A single direction separates all collisions even when different
row groups use different radii of holomorphy. -/
theorem divide_walls {x b : Fin k → ℝ} (hb : ∀ i, 0 < b i) (hmono : Monotone b)
    (s : Finset (Fin k × Fin k)) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hs : ∀ p ∈ s, p.1 < p.2 ∧ x p.2 < x p.1 ∧ dividedGap x b p ≤ R/2)
    (f : (Fin k → ℂ) → ℂ)
    (hf : ∀ p ∈ disk x b (R*3^k), DifferentiableAt ℂ f p)
    (hbound : ∀ p ∈ disk x b (R*3^k), ‖f p‖ ≤ M)
    (hz : ∀ e ∈ s, ∀ p, p e.1 = p e.2 → f p = 0) :
    ‖f (fun i => (x i:ℂ))‖ ≤ M * ∏ e ∈ s, (dividedGap x b e/(R/2)) := by
  obtain ⟨u,hu,hd,hsep⟩ := exists_scaled_direction x b hb hmono s
    (fun e he => ⟨(hs e he).1,(hs e he).2.1⟩)
  let a (e : Fin k × Fin k) := ((x e.1-x e.2)/(u e.2-u e.1):ℝ)
  have h₁ (e) (he : e ∈ s) : u e.1 < u e.2 := sub_pos.mp ((hb _).trans_le (hd e he))
  have h₂ (e) (he : e ∈ s) : ‖(a e:ℂ)‖ ≤ dividedGap x b e := by
    have hu' := sub_pos.mpr (h₁ e he)
    have hx := sub_pos.mpr (hs e he).2.1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hx hu')]
    exact div_le_div_of_nonneg_left hx.le (hb _) (hd e he)
  have hdisk (t : ℂ) (ht : t ∈ closedBall (0:ℂ) R) : line x u t ∈ disk x b (R*3^k) := by
    intro i
    rw [line,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (by simpa using ht) (hu i) (abs_nonneg _) hR.le
  have hline (t : ℂ) : DifferentiableAt ℂ (line x u) t := by
    apply differentiableAt_pi.mpr
    intro i
    unfold line; fun_prop
  have H := disk_division s (fun e => (a e:ℂ)) hR hM
    (fun e he => (h₂ e he).trans (hs e he).2.2)
    (fun _ hp _ hq h => hsep hp hq (Complex.ofReal_injective h)) (f ∘ line x u)
    (fun t ht => ((hf _ (hdisk t ht)).comp t (hline _)).differentiableWithinAt)
    (fun t ht => hbound _ (hdisk t (sphere_subset_closedBall ht)))
    (fun e he => hz e he _ (line_collision (h₁ e he)))
  rw [Function.comp_apply,show line x u 0 = (fun i => (x i:ℂ)) by funext i; simp [line]] at H
  exact H.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity)
    (fun e he => div_le_div_of_nonneg_right (h₂ e he) (half_pos hR).le)) hM)

theorem disk_perm {x b : Fin k → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {σ : Perm (Fin k)} (hσ : ∀ i, |x (σ i)-x i| ≤ δ/2*b i ∧ b (σ i) ≤ 2*b i)
    {p : Fin k → ℂ} (hp : p ∈ disk x b (δ/4)) : p ∘ σ ∈ disk x b δ := by
  intro i
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x (σ i):ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Function.comp_apply]
  linarith only [hp (σ i),(hσ i).1,mul_le_mul_of_nonneg_left (hσ i).2 hδ.le]

/-- Alternation gives one small factor for every transposition in the chosen
set, including intersections of arbitrarily many walls. -/
theorem alternating_divide {x b : Fin k → ℝ} (hb : ∀ i, 0 < b i) (hmono : Monotone b)
    (s : Finset (Fin k × Fin k)) (G : Subgroup (Perm (Fin k))) {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 ≤ M) (hG : ∀ σ : G, ∀ i, |x (σ.val i)-x i| ≤ δ/2*b i ∧ b (σ.val i) ≤ 2*b i)
    (hs : ∀ e ∈ s, e.1 < e.2 ∧ x e.2 < x e.1 ∧
      dividedGap x b e ≤ δ / (4*3^k) / 2 ∧ swap e.1 e.2 ∈ G)
    (f : (Fin k → ℂ) → ℂ)
    (hf : ∀ p ∈ disk x b δ, DifferentiableAt ℂ f p)
    (hbound : ∀ p ∈ disk x b δ, ‖f p‖ ≤ M) :
    ‖alternating G f (fun i => (x i:ℂ))‖ ≤
      (Fintype.card G:ℝ) * M * ∏ e ∈ s, (dividedGap x b e/(δ/(4*3^k)/2)) := by
  have he : δ / (4*3^k) * 3^k = δ/4 := by field_simp
  apply divide_walls hb hmono s (by positivity) (by positivity)
    (fun e h => ⟨(hs e h).1,(hs e h).2.1,(hs e h).2.2.1⟩)
  · rw [he]
    intro p hp
    unfold alternating
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    exact (hf _ (disk_perm hδ (hG σ) hp)).comp p
      (show DifferentiableAt ℂ (fun y : Fin k → ℂ => y ∘ σ.val) p by
        apply differentiableAt_pi.mpr
        intro i; simp only [Function.comp_apply]; fun_prop)
  · rw [he]
    intro p hp
    unfold alternating
    apply (norm_sum_le _ _).trans
    suffices ∀ σ : G, ‖((σ.val.sign:ℤ):ℂ) * f (p ∘ σ.val)‖ ≤ M by
      simpa using (sum_le_sum (s:=univ) (fun σ _ => this σ))
    intro σ
    have h := hbound _ (disk_perm hδ (hG σ) hp)
    rcases Int.units_eq_one_or σ.val.sign with ha|ha <;> simpa [ha] using h
  · intro e h p hp
    exact alternating_zero _ _ (hs e h).1 (hs e h).2.2.2 hp

end
end Foulkes.FixedScale.Walls
