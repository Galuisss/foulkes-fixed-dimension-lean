import Foulkes.FixedScale.Spatial.AnalyticError
import Foulkes.FixedScale.Walls.Permute

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}

open Equiv Walls

theorem singleton_relabel (joint : Bool) (σ : Perm (Fin (r+2))) (y : Fin (r+2) → ℂ) :
    inversionSingletons joint (y ∘ σ) = inversionSingletons joint y := by
  simp only [inversionSingletons,Function.comp_apply,Equiv.prod_comp σ (fun i => 1-y i)]

theorem weyl_split (y : Fin (r+2) → ℂ) :
    inversionWeyl true (Function.update y 0 0) =
      (∏ i ∈ Ioi 0,-y i)*inversionWeyl false y := by
  unfold inversionWeyl
  conv_lhs => rw [Fin.prod_univ_succ]
  conv_rhs => rhs;rw [Fin.prod_univ_succ]
  simp only [true_or,Bool.false_eq_true,false_or,
    Fin.succ_ne_zero,ne_eq,not_false_eq_true,ite_true,ite_false,not_true_eq_false,
    prod_const_one,one_mul,Function.update_self,Function.update_of_ne,zero_sub]
  congr 1
  · exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_Ioi.mp hj).ne']
  exact prod_congr rfl fun i _ => prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (ne_of_gt ((Fin.zero_le _).trans_lt (mem_Ioi.mp hj)))]

theorem weyl_relabel (σ : Perm (Fin (r+2))) (y : Fin (r+2) → ℂ)
    (hy : ∀ i, y i ≠ 0) (hs : joint = true ∨ σ 0 = 0) :
    inversionWeyl joint (y ∘ σ) = ((σ.sign:ℤ):ℂ)*inversionWeyl joint y := by
  have he (z : Fin (r+2) → ℂ) : inversionWeyl true (z ∘ σ) =
      ((σ.sign:ℤ):ℂ)*inversionWeyl true z := by
    simpa only [inversionWeyl,true_or,ite_true,LargeBox.vandermondeFactor] using LargeBox.vandermonde_permute z σ
  cases joint
  · have h0 := hs.resolve_left (by decide)
    have ht : Function.update (y ∘ σ) 0 0 = Function.update y 0 0 ∘ σ := by
      funext i
      by_cases hi : i = 0
      · simp [hi,h0]
      simp [hi,show σ i ≠ 0 from fun hi' => hi (σ.injective (hi'.trans h0.symm))]
    have hu : (∏ i ∈ Ioi 0,-(y ∘ σ) i) = ∏ i ∈ Ioi 0,-y i := by
      apply prod_nbij' σ σ.symm
      · intro i hi;exact mem_Ioi.mpr (lt_of_le_of_ne (Fin.zero_le _)
          (fun h => (mem_Ioi.mp hi).ne (σ.injective (h0.trans h))))
      · intro i hi;exact mem_Ioi.mpr (lt_of_le_of_ne (Fin.zero_le _)
          (fun h => (mem_Ioi.mp hi).ne (h0.symm.trans (σ.eq_symm_apply.mp h))))
      all_goals simp
    have hv := he (Function.update y 0 0)
    rw [← ht,weyl_split,weyl_split,hu,mul_left_comm] at hv
    exact mul_left_cancel₀ (prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hy i)) hv
  exact he y

namespace Sample
variable (x : Sample r) (joint : Bool) (σ : Perm (Fin (r+2))) (v : Phases r)

def principalIntegrand (B : Finset (Fin (r+2))) (v : Phases r) :=
  Complex.exp (x.z.localLog joint v) * x.inversionWeylRatio joint (kept B (x.phi joint v)) *
    x.inversionSingletonRatio joint (x.phi joint v) * chord (x.inversionPhase joint v) *
    (padding joint v:ℂ)

def principal (B : Finset (Fin (r+2))) :=
  (x.inversionDomain joint).indicator (x.principalIntegrand joint B)

theorem leg_orbit (φ : Fin (r+2) → ℝ) :
    leg φ (base x.z.v ∘ σ) = x.inversionPoint (φ ∘ σ.symm) ∘ σ := by
  funext i
  simp [leg,base,inversionPoint,inversionRadius,chord]

theorem inversionPoint_ne (φ : Fin (r+2) → ℝ) (i) : x.inversionPoint φ i ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne') (Complex.exp_ne_zero _)

theorem kept_orbit (hf : ∀ i ∈ B, σ i = i) (φ : Fin (r+2) → ℝ) :
    kept B φ ∘ σ.symm = kept B (φ ∘ σ.symm) := by
  funext i
  have he : σ.symm i ∈ B ↔ i ∈ B := by
    constructor
    · intro h
      have ht := hf _ h
      rw [Equiv.apply_symm_apply] at ht
      exact ht ▸ h
    intro h
    rwa [show σ.symm i = i from σ.symm_apply_eq.mpr (hf _ h).symm]
  simp [kept,blank,he]

theorem error_orbit (hf : ∀ i ∈ B, σ i = i) (hs : joint = true ∨ σ 0 = 0)
    (hv : v ∈ x.inversionDomain joint) :
    ((σ.sign:ℤ):ℂ) * x.analyticError joint v B (base x.z.v ∘ σ) /
      Complex.ofReal (inversionWeyl joint x.inversionRadius) =
      (x.inversionKernel joint - x.principal joint B) (x.orbit joint σ v) := by
  have hw := (x.orbit_mem joint σ v).mpr hv
  rw [Pi.sub_apply,inversionKernel,principal,Set.indicator_of_mem hw,Set.indicator_of_mem hw,
    analyticError,orbit_base,leg_orbit,leg_orbit,kept_orbit σ hf,singleton_relabel,
    weyl_relabel σ _ (x.inversionPoint_ne _) hs,weyl_relabel σ _ (x.inversionPoint_ne _) hs]
  simp only [inversionIntegrand,principalIntegrand,orbit_phi,orbit_phase,inversionWeylRatio,
    inversionSingletonRatio,chord,padding,orbit_count]
  rcases Int.units_eq_one_or σ.sign with ht|ht <;> cases joint <;> simp [ht] <;> ring

variable (G : Subgroup (Perm (Fin (r+2))))

theorem error_eq (hf : ∀ σ : G, ∀ i ∈ B, σ.val i = i)
    (hs : ∀ σ : G, joint = true ∨ σ.val 0 = 0) :
    x.errorMean joint B G v =
      (∑ σ : G, (x.inversionKernel joint - x.principal joint B) (x.orbit joint σ.val v)) /
        (Fintype.card G:ℂ) := by
  by_cases hv : v ∈ x.inversionDomain joint
  · rw [errorMean,Set.indicator_of_mem hv,alternating,mul_comm (Fintype.card G:ℂ),
      ← div_div,sum_div]
    exact congrArg (· / (Fintype.card G:ℂ)) (sum_congr rfl
      (fun σ _ => x.error_orbit joint σ.val v (hf σ) (hs σ) hv))
  simp [errorMean,hv,principal,inversionKernel]

open MeasureTheory in
theorem integral_error (hf : ∀ σ : G, ∀ i ∈ B, σ.val i = i)
    (hs : ∀ σ : G, joint = true ∨ σ.val 0 = 0)
    (hi : Integrable (x.inversionKernel joint)) (hp : Integrable (x.principal joint B)) :
    Integrable (x.errorMean joint B G) ∧ (∫ v,x.errorMean joint B G v) =
      (∫ v,x.inversionKernel joint v) - ∫ v,x.principal joint B v := by
  have he : x.errorMean joint B G = _ := funext fun v => x.error_eq joint v G hf hs
  have hm (σ : G) (_ : σ ∈ univ) : Integrable (fun v =>
      (x.inversionKernel joint-x.principal joint B) (x.orbit joint σ.val v)) :=
    (x.orbit_preserving joint σ.val).integrable_comp_of_integrable (hi.sub hp)
  rw [he]
  refine ⟨(integrable_finsetSum _ hm).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ hm]
  simp_rw [x.orbit_integral joint]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact integral_sub hi hp

end Sample

end
end Foulkes.FixedScale.Spatial
