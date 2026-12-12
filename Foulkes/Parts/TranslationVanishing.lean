import Foulkes.Parts.TranslationDifferential

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset

noncomputable section

variable {t q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem sum_on_exterior_degree {A : Type*} [AddCommMonoid A] (f : Finset (Fin t) → A)
    (hf : ∀ s, s.card ≠ q → f s = 0) :
    (∑ s, f s) = ∑ s : ExteriorLabel t q, f s.val := by
  rw [← sum_filter_of_ne (p := fun s => s.card = q) (fun s _ hn => by
    by_contra hs
    exact hn (hf s hs))]
  exact sum_subtype _ (fun s => by simp) _

theorem re_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reLm f s

theorem re_inner_real_smul (x y : V) (c : ℝ) :
    (⟪(c : ℂ) • x, y⟫_ℂ).re = c * (⟪x, y⟫_ℂ).re := by
  rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem re_inner_self (v : V) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) v

theorem exteriorCouplingEnergy_eq_inner (E : Fin t → Fin t → Module.End ℂ V)
    (z : ExteriorVectors t V) (hGrade : ∀ s : Finset (Fin t), s.card ≠ q → z s = 0) :
    exteriorCouplingEnergy E (fun s : ExteriorLabel t q => z s.val) =
      (⟪((∑ i, ∑ j, exteriorCreate i * exteriorContract j * exteriorCoeffAction (E j i)) :
        Module.End ℂ (ExteriorVectors t V)) z, z⟫_ℂ).re := by
  simp only [LinearMap.sum_apply, sum_inner, re_sum]
  unfold exteriorCouplingEnergy
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [PiLp.inner_apply, re_sum, sum_on_exterior_degree (q := q) _
    (fun s hs => by rw [hGrade s hs, inner_zero_right, Complex.zero_re]), sum_comm]
  apply sum_congr rfl
  intro u _
  change (∑ s : ExteriorLabel t q, exteriorExchange i j s u * (⟪E j i (z s.val), z u.val⟫_ℂ).re) =
    (⟪exteriorCreate i (exteriorContract j (exteriorCoeffAction (E j i) z)) u.val, z u.val⟫_ℂ).re
  rw [exteriorCreate_contract_apply]
  simp only [exteriorCoeffAction_apply, sum_inner, re_sum, re_inner_real_smul]

theorem exterior_head_apply (H : Module.End ℂ V) (z : ExteriorVectors t V) (h : ℝ)
    (hHead : ∀ s, H (z s) = (h : ℂ) • z s)
    (hGrade : ∀ s : Finset (Fin t), s.card ≠ q → z s = 0) :
    ((∑ i, exteriorCreate i * exteriorContract i * exteriorCoeffAction H) :
      Module.End ℂ (ExteriorVectors t V)) z =
      (((q : ℝ) * h : ℝ) : ℂ) • z := by
  apply PiLp.ext
  intro s
  simp only [LinearMap.sum_apply]
  have hLocal (i : Fin t) :
      ((exteriorCreate i * exteriorContract i * exteriorCoeffAction H) :
        Module.End ℂ (ExteriorVectors t V)) z s = if i ∈ s then (h : ℂ) • z s else 0 := by
    change exteriorCreate i (exteriorContract i (exteriorCoeffAction H z)) s = _
    rw [exteriorCreate_contract_diag_apply, exteriorCoeffAction_apply, hHead]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, hLocal]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  by_cases hs : s.card = q
  · rw [hs, Complex.ofReal_mul, Complex.ofReal_natCast]
  · rw [hGrade s hs, smul_zero, smul_zero]

private theorem exterior_sum_norm_sq (z : ExteriorVectors t V)
    (hGrade : ∀ s : Finset (Fin t), s.card ≠ q → z s = 0) :
    ‖z‖ ^ 2 = ∑ s : ExteriorLabel t q, ‖z s.val‖ ^ 2 := by
  rw [← re_inner_self, PiLp.inner_apply, re_sum]
  simp only [re_inner_self]
  exact sum_on_exterior_degree _ (fun s hs => by rw [hGrade s hs, norm_zero, zero_pow (by decide)])

/-- In positive exterior degree, the highest-weight harmonic space vanishes
as soon as the head eigenvalue exceeds the largest tail weight minus one. -/
theorem translation_harmonic_eq_zero [FiniteDimensional ℂ V]
    (R L : Fin t → Module.End ℂ V) (H : Module.End ℂ V) (E : Fin t → Fin t → Module.End ℂ V)
    (hLie : ∀ i j, R i * L j - L j * R i = (if i = j then H else 0) - E j i)
    (hAdj : ∀ i, (R i).adjoint = L i) (hEAdj : ∀ i j, (E i j).adjoint = E j i)
    (z : ExteriorVectors t V) (hq : 0 < q) (hGrade : ∀ s : Finset (Fin t), s.card ≠ q → z s = 0)
    (h : ℝ) (hHead : ∀ s, H (z s) = (h : ℂ) • z s)
    (μ : Fin t → ℕ) (m : ℕ) (hm : ∀ i, μ i ≤ m) (hGap : (m : ℝ) - 1 < h)
    (hDiag : ∀ i (s : ExteriorLabel t q), i ∈ s.val → E i i (z s.val) = ((μ i : ℂ) - 1) • z s.val)
    (hHigh : ∀ i j, j < i → ∀ s u : ExteriorLabel t q, exteriorExchange i j s u ≠ 0 →
      E j i (z s.val) = -(exteriorExchange i j s u : ℂ) • z u.val)
    (hClosed : translationDifferential R z = 0) (hCoclosed : translationCodifferential L z = 0) :
    z = 0 := by
  have hL := congrArg (fun D : Module.End ℂ (ExteriorVectors t V) => D z)
    (translation_laplacian_eq R L H E hLie)
  simp only [LinearMap.add_apply, Module.End.mul_apply, hClosed, hCoclosed, map_zero, add_zero,
    LinearMap.sub_apply] at hL
  have hA := congrArg (fun v : ExteriorVectors t V => (⟪v,z⟫_ℂ).re) hL
  rw [inner_zero_left, Complex.zero_re, inner_sub_left, inner_add_left, Complex.sub_re,
    Complex.add_re, exterior_head_apply H z h hHead hGrade, re_inner_real_smul, re_inner_self,
    ← exteriorCouplingEnergy_eq_inner E z hGrade] at hA
  have hPos : 0 ≤ (⟪((∑ i, exteriorCoeffAction (L i * R i)) :
      Module.End ℂ (ExteriorVectors t V)) z, z⟫_ℂ).re := by
    simp only [LinearMap.sum_apply, sum_inner, re_sum]
    apply sum_nonneg
    intro i _
    rw [PiLp.inner_apply, re_sum]
    apply sum_nonneg
    intro s _
    rw [exteriorCoeffAction_apply, Module.End.mul_apply, ← hAdj, LinearMap.adjoint_inner_left,
      re_inner_self]
    exact sq_nonneg _
  have he := exteriorCouplingEnergy_le E (fun s : ExteriorLabel t q => z s.val) μ m hEAdj hm hDiag hHigh
  rw [← exterior_sum_norm_sq z hGrade] at he
  by_contra hz
  have hPos' : 0 < (q : ℝ) * (h - ((m : ℝ) - 1)) * ‖z‖ ^ 2 := by
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hq) (sub_pos.mpr hGap)) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  nlinarith only [hA,hPos,he,hPos']

end
end Foulkes.FixedScale.Parts
