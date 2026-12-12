import Foulkes.Transition.EmptyCenter.Spectrum
import Foulkes.Transition.EmptyCenter.Singleton
import Foulkes.Transition.EmptyCenter.Numerator
import Foulkes.FixedScale.Spatial.Symmetrize

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Real Spatial Spatial.Saddle Walls Equiv ActiveShell
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ}

def centerCost (x : Sample r) (b : ℕ) (e R B : ℝ) : ℝ :=
  16*e*spectralCost r 0*(r+3:ℝ) + singletonVarianceConstant r/volume x.z.v +
    exp (-(x.d:ℝ)*slack x.z.v 0/4)*shellVarianceConstant r +
    4*R*b*B^2/(width x.z.v 0^2*x.z.mass 0)

theorem centerCost_nonneg (x : Sample r) (b : ℕ) {e R B : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) :
    0 ≤ centerCost x b e R B := by
  have := upper_pos r 0
  have := lowerConstant_pos r 0
  have := zero_lt_one.trans_le (volume_ge x.z.neg)
  have := x.z.mass_pos 0
  have := x.z.width_pos 0
  unfold centerCost singletonVarianceConstant shellVarianceConstant
  positivity

theorem mixedCenter_error (x : Sample r) (q : Configuration r)
    (hx : x.d = q.a) (hu : x.u = 0) (hw : 2^(r+3) < x.w 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {e R B : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8)
    (hR : 0 ≤ R) (hR' : R ≤ 1/2) (s ξ : ℂ)
    (hξ : ∀ i : Fin (r+1), ‖ξ‖ ≤ e*slack x.z.v i.succ)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk x.z.v (slack x.z.v) e) (V : Phases r)
    (hoccup : ∀ n ∈ ({q.a,q.b} : Finset ℕ), ∀ i ∈ range q.b, ‖(n:ℂ)+i+1-s‖ ≤ B)
    (hPole : ∀ n ∈ ({q.a,q.b} : Finset ℕ), ∀ i ∈ range q.b, ∀ τ ∈ Set.Icc (0:ℝ) 1,
      ‖Complex.exp (p 0*((n:ℂ)+i+1-s) + (phase (x.phi false V) 0*((n:ℂ)+i+1-s))*(τ:ℂ))‖ ≤ R) :
    ‖mixedCenter q t s ξ p (x.phi false V)-x.z.localLog false V‖ ≤ centerCost x q.b e R B*‖V‖^2 := by
  let F := x.z.localLog false V
  let C := centerCost x q.b e R B*‖V‖^2
  have ha : 1 ≤ x.d := hx ▸ ((by decide : 1 ≤ 2).trans q.a_ge_two)
  have h (d n : ℕ) (hd : x.d ≤ d) (hd' : d ≤ q.b) (hn : n ∈ ({q.a,q.b} : Finset ℕ)) :
      ‖endpointCenter d n s ξ p (x.phi false V)-F‖ ≤ C := by
    rw [endpointCenter_split ha hd]
    have he₁ := commonCenter_error x hu hw he he' hξ hp V
    have he₂ := singletonCenter_bound x hu hw he he' hξ hp V
    have he₃ := shellCenter_bound (b:=d) x hu hw he he' hξ hp V
    have he₄ := numeratorCenter_bound x d n s p V hR hR'
      (fun i hi => hoccup n hn i (mem_range.mpr ((mem_range.mp hi).trans_le hd')))
      (fun i hi => hPole n hn i (mem_range.mpr ((mem_range.mp hi).trans_le hd')))
    have hd₀ := x.z.width_pos 0
    have hmass := x.z.mass_pos 0
    have he₅ : 4*R*d*B^2/(width x.z.v 0^2*x.z.mass 0)*‖V‖^2 ≤
        4*R*q.b*B^2/(width x.z.v 0^2*x.z.mass 0)*‖V‖^2 := by gcongr
    let U := (∑ α ∈ parts (r+2) x.d 2, letterCenter ξ p (x.phi false V) (part α))-F
    let G := ∑ i, letterCenter ξ p (x.phi false V) (Pi.single i 1)
    let H := ∑ α ∈ added (r+2) x.d d, letterCenter ξ p (x.phi false V) (part α)
    let D := numeratorCenter d n s p (x.phi false V)
    have hEq : (U+F+G+H-D)-F = U+G+H-D := by ring
    have heq : (∑ α ∈ parts (r+2) x.d 2, letterCenter ξ p (x.phi false V) (part α)) =
        U+F := by unfold U; rw [sub_add_cancel]
    rw [heq]
    change ‖(U+F+G+H-D)-F‖ ≤ _
    rw [hEq]
    calc
      _ ≤ ‖U‖+‖G‖+‖H‖+‖D‖ := (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le (U+G) H).trans (add_le_add (norm_add_le U G) le_rfl)) le_rfl)
      _ ≤ _ := (add_le_add (add_le_add (add_le_add he₁ he₂) he₃) (he₄.trans he₅)).trans_eq
        (by unfold C centerCost; ring)
  rw [mixedCenter,show _ - F =
      (1-(t:ℂ))*(endpointCenter q.a q.b s ξ p (x.phi false V)-F) +
        (t:ℂ)*(endpointCenter q.b q.a s ξ p (x.phi false V)-F) by ring]
  refine (norm_add_le _ _).trans ?_
  have hn := Complex.norm_real t
  have ht₀ := Real.norm_of_nonneg ht.1
  have ht₁ := Real.norm_of_nonneg (sub_nonneg.mpr ht.2)
  simp only [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,ht₀,ht₁]
  have h₀ := h q.a q.b hx.le q.a_le_b (mem_insert_of_mem (mem_singleton_self _))
  have h₁ := h q.b q.a (hx.le.trans q.a_le_b) le_rfl (mem_insert_self _ _)
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₁ ht.1)).trans_eq (by ring)

private theorem letterCenter_relabel (σ : Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (ξ : ℂ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (β : Fin (r+2) → ℕ) :
    letterCenter ξ (p ∘ σ) (φ ∘ σ) (β ∘ σ) = letterCenter ξ p φ β := by
  have hn (i : Fin (r+2)) : σ i = 0 → i = 0 := fun h => σ.injective (h.trans hσ.symm)
  have ht : hasTail (β ∘ σ) ↔ hasTail β := by
    constructor
    · rintro ⟨i,hi⟩
      have hz : σ i.succ ≠ 0 := fun h => i.succ_ne_zero (hn _ h)
      obtain ⟨j,hj⟩ := Fin.exists_succ_eq.mpr hz
      exact ⟨j,by simpa only [Function.comp_apply,← hj] using hi⟩
    · rintro ⟨i,hi⟩
      have hz : σ.symm i.succ ≠ 0 := by
        intro h
        have he := congrArg σ h
        rw [Equiv.apply_symm_apply,hσ] at he
        exact i.succ_ne_zero he
      obtain ⟨j,hj⟩ := Fin.exists_succ_eq.mpr hz
      refine ⟨j,?_⟩
      change 0 < β (σ j.succ)
      rwa [hj,Equiv.apply_symm_apply]
  simp only [letterCenter,tilt,ht,Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (β i:ℂ)*p i),
    Equiv.sum_comp σ (fun i => (β i:ℝ)*φ i)]

theorem mixedCenter_relabel (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (σ : Perm (Fin (r+2))) (hσ : σ 0 = 0) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) :
    mixedCenter q t s ξ (p ∘ σ) (φ ∘ σ) = mixedCenter q t s ξ p φ := by
  have h (d n : ℕ) (hd : 1 ≤ d) :
      endpointCenter d n s ξ (p ∘ σ) (φ ∘ σ) = endpointCenter d n s ξ p φ := by
    have hs : added (r+2) d d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro α hα
      have ht := part_total α
      have hh := (mem_added α).mp hα
      unfold degree at hh
      omega
    simp only [endpointCenter_split hd le_rfl,hs,sum_empty,add_zero]
    have hA : (∑ α ∈ parts (r+2) d 2, letterCenter ξ (p ∘ σ) (φ ∘ σ) (part α)) =
        ∑ α ∈ parts (r+2) d 2, letterCenter ξ p φ (part α) := by
      simp only [parts,sum_filter]
      symm
      apply Fintype.sum_equiv (relabel d σ)
      intro α
      rw [part_relabel,letterCenter_relabel σ hσ]
      simp only [Function.comp_apply,Equiv.sum_comp σ (part α)]
    have hB : (∑ i, letterCenter ξ (p ∘ σ) (φ ∘ σ) (Pi.single i 1)) =
        ∑ i, letterCenter ξ p φ (Pi.single i 1) := by
      symm
      apply Fintype.sum_equiv σ.symm
      intro i
      have he : (Pi.single (σ.symm i) (1:ℕ) : Fin (r+2) → ℕ) = Pi.single i 1 ∘ σ := by
        funext j
        by_cases h : j = σ.symm i
        · subst j; simp
        simp only [Pi.single_eq_of_ne h,Function.comp_apply]
        rw [Pi.single_eq_of_ne (fun hh => h (σ.eq_symm_apply.mpr hh))]
      rw [he,letterCenter_relabel σ hσ]
    simp only [hA,hB,numeratorCenter,Function.comp_apply,phase,hσ]
  have ha : 1 ≤ q.a := (by decide : 1 ≤ 2).trans q.a_ge_two
  simp only [mixedCenter,h _ _ ha,h _ _ (ha.trans q.a_le_b)]

end
end Foulkes.FixedScale.Transition.EmptyCenter
