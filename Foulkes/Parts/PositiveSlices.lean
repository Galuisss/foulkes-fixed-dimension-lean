import Foulkes.Parts.OrbitProduct
import Foulkes.Parts.ShortSource

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Foulkes.TailStability

noncomputable section

variable {t : ℕ}

/-- Finite sums of orbit enumerators are closed under both sums and products. -/
def orbitSums (t : ℕ) : Subsemiring (P t) where
  toAddSubmonoid := AddSubmonoid.closure {p | IsOrbitPolynomial p}
  one_mem' := AddSubmonoid.subset_closure IsOrbitPolynomial.one
  mul_mem' := by
    intro p q hp hq
    induction hp, hq using AddSubmonoid.closure_induction₂ with
    | mem x y hx hy => exact AddSubmonoid.subset_closure (IsOrbitPolynomial.mul hx hy)
    | zero_left x hx => simp
    | zero_right x hx => simp
    | add_left x y z _ _ _ hx hy =>
      rw [add_mul]
      exact (AddSubmonoid.closure {p : P t | IsOrbitPolynomial p}).add_mem hx hy
    | add_right x y z _ _ _ hy hz =>
      rw [mul_add]
      exact (AddSubmonoid.closure {p : P t | IsOrbitPolynomial p}).add_mem hy hz

theorem IsOrbitPolynomial.mem_orbitSums {p : P t} (hp : IsOrbitPolynomial p) : p ∈ orbitSums t :=
  AddSubmonoid.subset_closure hp

theorem schurPositive_of_mem_orbitSums {p : P t} (hp : p ∈ orbitSums t) : SchurPositive p := by
  change p ∈ AddSubmonoid.closure {p | IsOrbitPolynomial p} at hp
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx => exact IsOrbitPolynomial.schurPositive hx
  | zero => exact SchurPositive.zero
  | add x y _ _ hx hy => exact hx.add hy

/-- The coefficients in the radial variable belong to the semiring of orbit sums. -/
def PositiveSlices (f : Polynomial (P t)) : Prop := ∀ i, f.coeff i ∈ orbitSums t

theorem PositiveSlices.zero : PositiveSlices (0 : Polynomial (P t)) := by
  intro i
  simp [zero_mem]

theorem PositiveSlices.monomial (i : ℕ) {p : P t} (hp : p ∈ orbitSums t) :
    PositiveSlices (Polynomial.monomial i p) := by
  intro j
  rw [Polynomial.coeff_monomial]
  split
  · exact hp
  · exact zero_mem _

theorem PositiveSlices.add {f g : Polynomial (P t)} (hf : PositiveSlices f) (hg : PositiveSlices g) :
    PositiveSlices (f + g) := by
  intro i
  rw [Polynomial.coeff_add]
  exact add_mem (hf i) (hg i)

theorem PositiveSlices.sum {A : Type*} (s : Finset A) (f : A → Polynomial (P t))
    (hf : ∀ a ∈ s, PositiveSlices (f a)) : PositiveSlices (∑ a ∈ s, f a) := by
  intro i
  change (Polynomial.lcoeff (P t) i) (∑ a ∈ s, f a) ∈ orbitSums t
  rw [map_sum]
  exact sum_mem fun a ha => hf a ha i

theorem PositiveSlices.mul {f g : Polynomial (P t)} (hf : PositiveSlices f) (hg : PositiveSlices g) :
    PositiveSlices (f * g) := by
  intro i
  rw [Polynomial.coeff_mul]
  exact sum_mem fun a _ => mul_mem (hf a.1) (hg a.2)

theorem PositiveSlices.prod {A : Type*} (s : Finset A) (f : A → Polynomial (P t))
    (hf : ∀ a ∈ s, PositiveSlices (f a)) : PositiveSlices (∏ a ∈ s, f a) := by
  induction s using Finset.induction with
  | empty =>
    simpa only [prod_empty, Polynomial.monomial_zero_left, Polynomial.C_1] using
      (PositiveSlices.monomial 0 (one_mem (orbitSums t)))
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a (mem_insert_self _ _)).mul (ih fun b hb => hf b (mem_insert_of_mem hb))

theorem coeff_shellProduct {s : Finset ℕ} (t n : ℕ) (d : ℕ → ℕ) :
    PowerSeries.coeff n (∏ i ∈ s, shell t (d i)) =
      ∑ m ∈ finsuppAntidiag s n, ∏ i ∈ s, plethysmWeight t (d i) (m i) := by
  rw [PowerSeries.coeff_prod]
  rfl

theorem firstRowPlethysm_mem_orbitSums (t d n : ℕ) :
    firstRowPlethysm t d n ∈ orbitSums t := by
  rw [← series_coeff, series, PowerSeries.coeff_prod]
  exact sum_mem fun m _ => prod_mem fun i _ =>
    (IsOrbitPolynomial.plethysm t i (m i)).mem_orbitSums

theorem finSuccEquiv_rename (p : P t) :
    MvPolynomial.finSuccEquiv ℤ t (rename Fin.succ p) = Polynomial.C p := by
  have h : (MvPolynomial.finSuccEquiv ℤ t).toAlgHom.comp (rename Fin.succ) =
      (Polynomial.C : P t →+* Polynomial (P t)).toIntAlgHom := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, AlgEquiv.coe_toAlgHom, finSuccEquiv_X_succ]
    rfl
  exact DFunLike.congr_fun h p

theorem radialRegrade_plethysmWeight_positiveSlices (t d n : ℕ) :
    PositiveSlices (MvPolynomial.finSuccEquiv ℤ t (radialRegrade t (plethysmWeight (t + 1) d n))) := by
  rw [radialRegrade_homogeneous (plethysmWeight_isHomogeneous (t + 1) d n),
    firstOne_plethysmWeight, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_rename,
    mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  exact PositiveSlices.monomial _ (firstRowPlethysm_mem_orbitSums t d n)

theorem radialRegrade_E_positiveSlices (t B : ℕ) :
    PositiveSlices (MvPolynomial.finSuccEquiv ℤ t (radialRegrade t (E (t + 1) B))) := by
  simp only [E, nonSingletons, coeff_shellProduct (t + 1) _ (fun i => i + 2), map_sum, map_prod]
  apply PositiveSlices.sum
  intro v _
  apply PositiveSlices.sum
  intro m _
  apply PositiveSlices.prod
  intro i _
  exact radialRegrade_plethysmWeight_positiveSlices t (i + 2) (m i)

end
end Foulkes.FixedScale.Parts
