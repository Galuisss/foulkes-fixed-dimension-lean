import Foulkes.Parts.TriangularDetect
import Foulkes.Finite.CharacterContingency
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Representation OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

private def jointExponent (u w : PositionColourings I (Fin t)) : (Fin t × Fin t) →₀ ℕ :=
  ∑ p : I, Finsupp.single (u p,w p) 1

private theorem jointExponent_apply (u w : PositionColourings I (Fin t)) (i j : Fin t) :
    jointExponent u w (i,j) = jointContent u w i j := by
  simp only [jointExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, jointContent,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

private def changePolynomial {l : Fin t → ℕ}
    (v : ContentColourings I (Fin t) l →₀ ℂ) (u : PositionColourings I (Fin t)) :
    MvPolynomial (Fin t × Fin t) ℂ :=
  ∑ w : ContentColourings I (Fin t) l, monomial (jointExponent u w.val) (v w)

private theorem eval_changePolynomial {l : Fin t → ℕ}
    (v : ContentColourings I (Fin t) l →₀ ℂ) (u : PositionColourings I (Fin t))
    (A : Matrix (Fin t) (Fin t) ℂ) :
    eval (fun p : Fin t × Fin t => A p.1 p.2) (changePolynomial v u) =
      ∑ w : ContentColourings I (Fin t) l, v w * colourChangeKernel A u w.val := by
  rw [changePolynomial, map_sum]
  apply sum_congr rfl
  intro w _
  rw [← mul_one (v w), ← C_mul_monomial, jointExponent, monomial_sum_one]
  simp only [map_mul, map_prod, eval_C, colourChangeKernel, eval_monomial]
  simp

private theorem word_intertwiner_depends_on_jointExponent {l m : Fin t → ℕ}
    (f : IntertwiningMap (Y I l) (Y I m)) (u u' : ContentColourings I (Fin t) m)
    (w w' : ContentColourings I (Fin t) l) (h : jointExponent u.val w.val = jointExponent u'.val w'.val) :
    f (Finsupp.single w 1) u = f (Finsupp.single w' 1) u' := by
  have htab : jointContent u.val w.val = jointContent u'.val w'.val := by
    ext i j
    rw [← jointExponent_apply, ← jointExponent_apply, h]
  obtain ⟨g,hu,hw⟩ := exists_permutation_of_jointContent_eq u.val u'.val w.val w'.val htab
  have hu' : g • u = u' := Subtype.ext (funext fun p => by
    change u.val (g.symm p) = u'.val p
    simpa only [Equiv.apply_symm_apply] using (hu (g.symm p)).symm)
  have hw' : g • w = w' := Subtype.ext (funext fun p => by
    change w.val (g.symm p) = w'.val p
    simpa only [Equiv.apply_symm_apply] using (hw (g.symm p)).symm)
  have hf := IntertwiningMap.isIntertwining (Y I l) (Y I m) f g (Finsupp.single w 1)
  change f (Y I l g (Finsupp.single w 1)) = Y I m g (f (Finsupp.single w 1)) at hf
  rw [permutationRep_single, hw'] at hf
  have he := congrArg (fun p : ContentColourings I (Fin t) m →₀ ℂ => p (g • u)) hf
  change f (Finsupp.single w' 1) (g • u) =
    Finsupp.mapDomain (g • ·) (f (Finsupp.single w 1)) (g • u) at he
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g), hu'] at he
  exact he.symm

/-- In a weight space of the position-permutation action, the highest subspace
is exactly the space fixed by all upper unitriangular substitutions. -/
theorem mem_highest_of_upperFixed {l : Fin t → ℕ}
    {v : ContentColourings I (Fin t) l →₀ ℂ} (hv : UpperFixed v) :
    v ∈ (space I l).toSubmodule := by
  intro m _ hm f
  ext u : 1
  change f v u = 0
  have hlevel : level (colouringContent u.val) < level l := by rw [funext u.property]; exact hm
  have hpoly : changePolynomial v u.val = 0 := by
    apply MvPolynomial.funext
    intro A
    let A' : Matrix (Fin t) (Fin t) ℂ := Matrix.of (fun i j => A (i,j))
    change eval (fun p => A' p.1 p.2) (changePolynomial v u.val) = _
    rw [eval_changePolynomial, map_zero]
    exact lowerCoeff_eq_zero_of_upperFixed hv A' u.val hlevel
  let val (e : (Fin t × Fin t) →₀ ℕ) : ℂ :=
    if h : ∃ w : ContentColourings I (Fin t) l, jointExponent u.val w.val = e then
      f (Finsupp.single h.choose 1) u else 0
  let ev : MvPolynomial (Fin t × Fin t) ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.linearCombination ℂ val).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  have hval (w : ContentColourings I (Fin t) l) : val (jointExponent u.val w.val) = f (Finsupp.single w 1) u := by
    let h : ∃ x : ContentColourings I (Fin t) l, jointExponent u.val x.val = jointExponent u.val w.val :=
      ⟨w,rfl⟩
    change (if h : ∃ x : ContentColourings I (Fin t) l, jointExponent u.val x.val = jointExponent u.val w.val
      then f (Finsupp.single h.choose 1) u else 0) = _
    rw [dite_eq_left h]
    exact word_intertwiner_depends_on_jointExponent f u u h.choose w h.choose_spec
  have hvsum : v = ∑ w : ContentColourings I (Fin t) l, Finsupp.single w (v w) := by
    exact v.sum_single.symm.trans (Finsupp.sum_fintype v _ (fun _ => Finsupp.single_zero _))
  calc
    f v u = ∑ w : ContentColourings I (Fin t) l, v w * f (Finsupp.single w 1) u := by
      conv_lhs => rw [hvsum]
      rw [map_sum, Finsupp.finsetSum_apply]
      apply sum_congr rfl
      intro w _
      have hs : Finsupp.single w (v w) = v w • Finsupp.single w 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul]
    _ = ev (changePolynomial v u.val) := by
      rw [changePolynomial, map_sum]
      apply sum_congr rfl
      intro w _
      change v w * f (Finsupp.single w 1) u =
        Finsupp.linearCombination ℂ val (Finsupp.single (jointExponent u.val w.val) (v w))
      rw [Finsupp.linearCombination_single, hval, smul_eq_mul]
    _ = 0 := by rw [hpoly, map_zero]

theorem mem_highest_iff_upperFixed {l : Fin t → ℕ}
    {v : ContentColourings I (Fin t) l →₀ ℂ} :
    v ∈ (space I l).toSubmodule ↔ UpperFixed v :=
  ⟨upperFixed_of_mem_highest, mem_highest_of_upperFixed⟩

/-- Content substitutions by matrices detect preservation by every
position-intertwining map, also for a common matrix on multiple copies. -/
theorem wordIntertwiner_mem_of_colourChange_mem {J : Type} [Fintype J]
    {l m : Fin t → ℕ} (U : Submodule ℂ (J → ContentColourings I (Fin t) m →₀ ℂ))
    (v : J → ContentColourings I (Fin t) l →₀ ℂ)
    (hv : ∀ A : Matrix (Fin t) (Fin t) ℂ, (fun c => colourChangeMap A l m (v c)) ∈ U)
    (f : IntertwiningMap (Y I l) (Y I m)) : (fun c => f (v c)) ∈ U := by
  classical
  by_contra h
  obtain ⟨F,hF,hU⟩ := U.exists_dual_map_eq_bot_of_notMem h inferInstance
  let α (c : J) (u : (ContentColourings I (Fin t) m)) : ℂ := F (LinearMap.single ℂ (fun _ : J => (ContentColourings I (Fin t) m) →₀ ℂ) c (Finsupp.single u 1))
  have hExpand (y : J → (ContentColourings I (Fin t) m) →₀ ℂ) : F y = ∑ c, ∑ u : (ContentColourings I (Fin t) m), α c u * y c u := by
    have he : y = ∑ c, LinearMap.single ℂ (fun _ : J => (ContentColourings I (Fin t) m) →₀ ℂ) c (y c) := by
      simpa only [LinearMap.single_apply] using
        (LinearMap.sum_single_apply (fun _ : J => (ContentColourings I (Fin t) m) →₀ ℂ) y).symm
    conv_lhs => rw [he]
    rw [map_sum]
    apply sum_congr rfl
    intro c _
    have hs : y c = ∑ u : (ContentColourings I (Fin t) m), (y c u) • Finsupp.single u (1 : ℂ) := by
      have hu : y c = ∑ u : (ContentColourings I (Fin t) m), Finsupp.single u (y c u) :=
        (y c).sum_single.symm.trans (Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _))
      simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using hu
    conv_lhs => rw [hs]
    simp only [map_sum,map_smul,smul_eq_mul,α,mul_comm]
  let P : MvPolynomial (Fin t × Fin t) ℂ := ∑ c, ∑ u : (ContentColourings I (Fin t) m), α c u • changePolynomial (v c) u.val
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro A
    let B : Matrix (Fin t) (Fin t) ℂ := Matrix.of (fun i j => A (i,j))
    have hf : F (fun c => colourChangeMap B l m (v c)) = 0 := by
      have he : F (fun c => colourChangeMap B l m (v c)) ∈ U.map F := ⟨_,hv B,rfl⟩
      rwa [hU,Submodule.mem_bot] at he
    rw [hExpand] at hf
    change eval (fun p => B p.1 p.2) P = 0
    unfold P
    simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,eval_changePolynomial]
    simp only [colourChangeMap_apply] at hf
    exact hf
  let C (e : (Fin t × Fin t) →₀ ℕ) : ℂ :=
    if h : ∃ u : (ContentColourings I (Fin t) m), ∃ w : ContentColourings I (Fin t) l, jointExponent u.val w.val = e then
      f (Finsupp.single h.choose_spec.choose 1) h.choose else 0
  have hCoeff (u : (ContentColourings I (Fin t) m)) (w : ContentColourings I (Fin t) l) :
      C (jointExponent u.val w.val) = f (Finsupp.single w 1) u := by
    let h : ∃ u' : (ContentColourings I (Fin t) m), ∃ w' : ContentColourings I (Fin t) l, jointExponent u'.val w'.val =
        jointExponent u.val w.val := ⟨u,w,rfl⟩
    change (if h : ∃ u' : (ContentColourings I (Fin t) m), ∃ w' : ContentColourings I (Fin t) l,
      jointExponent u'.val w'.val = jointExponent u.val w.val then
        f (Finsupp.single h.choose_spec.choose 1) h.choose else 0) = _
    rw [dite_eq_left h]
    exact word_intertwiner_depends_on_jointExponent f h.choose u h.choose_spec.choose w h.choose_spec.choose_spec
  let L : MvPolynomial (Fin t × Fin t) ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.linearCombination ℂ C).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  have hRead (y : ContentColourings I (Fin t) l →₀ ℂ) (u : (ContentColourings I (Fin t) m)) :
      L (changePolynomial y u.val) = f y u := by
    have hSum : y = ∑ w : ContentColourings I (Fin t) l, Finsupp.single w (y w) :=
      y.sum_single.symm.trans (Finsupp.sum_fintype y _ (fun _ => Finsupp.single_zero _))
    unfold changePolynomial
    conv_rhs => rw [hSum]
    rw [map_sum,map_sum,Finsupp.finsetSum_apply]
    apply sum_congr rfl
    intro w _
    change Finsupp.linearCombination ℂ C (Finsupp.single (jointExponent u.val w.val) (y w)) =
      f (Finsupp.single w (y w)) u
    have hs : Finsupp.single w (y w) = y w • Finsupp.single w (1 : ℂ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [hs,Finsupp.linearCombination_single,hCoeff,map_smul,Finsupp.smul_apply]
  apply hF
  rw [hExpand]
  have he := congrArg L hP
  unfold P at he
  simpa only [map_sum,map_smul,map_zero,hRead,smul_eq_mul] using he

end
end Foulkes.FixedScale.Parts
