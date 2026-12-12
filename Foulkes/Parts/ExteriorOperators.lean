import Foulkes.Parts.TranslationEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset

noncomputable section

variable {t : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev ExteriorVectors (t : ℕ) (V : Type*) := PiLp 2 (fun _ : Finset (Fin t) => V)

private theorem insertionSign_sq (s : Finset (Fin t)) (i : Fin t) :
    exteriorInsertionSign s i * exteriorInsertionSign s i = 1 := by
  rw [exteriorInsertionSign, ← mul_pow]
  simp

private theorem insertionSign_insert {s : Finset (Fin t)} {i j : Fin t} (hj : j ∉ s) :
    exteriorInsertionSign (insert j s) i =
      if j < i then -exteriorInsertionSign s i else exteriorInsertionSign s i := by
  by_cases h : j < i
  · have hf : j ∉ s.filter (· < i) := fun hm => hj (mem_filter.1 hm).1
    rw [exteriorInsertionSign, filter_insert, ite_eq_left h, card_insert_of_notMem hf, pow_succ,
      ite_eq_left h, exteriorInsertionSign, mul_neg_one]
  · rw [exteriorInsertionSign, filter_insert, ite_eq_right h, ite_eq_right h]
    rfl

def exteriorCreate (i : Fin t) : ExteriorVectors t V →ₗ[ℂ] ExteriorVectors t V where
  toFun v := WithLp.toLp 2 (fun u =>
    if i ∈ u then (exteriorInsertionSign (u.erase i) i : ℂ) • v (u.erase i) else 0)
  map_add' v w := by
    apply PiLp.ext
    intro u
    by_cases hu : i ∈ u <;> simp [hu, smul_add]
  map_smul' c v := by
    apply PiLp.ext
    intro u
    by_cases hu : i ∈ u <;> simp [hu, smul_comm (c : ℂ)]

def exteriorContract (i : Fin t) : ExteriorVectors t V →ₗ[ℂ] ExteriorVectors t V where
  toFun v := WithLp.toLp 2 (fun u =>
    if i ∈ u then 0 else (exteriorInsertionSign u i : ℂ) • v (insert i u))
  map_add' v w := by
    apply PiLp.ext
    intro u
    by_cases hu : i ∈ u <;> simp [hu, smul_add]
  map_smul' c v := by
    apply PiLp.ext
    intro u
    by_cases hu : i ∈ u <;> simp [hu, smul_comm (c : ℂ)]

theorem exteriorCreate_apply (i : Fin t) (v : ExteriorVectors t V) (u : Finset (Fin t)) :
    exteriorCreate i v u =
      if i ∈ u then (exteriorInsertionSign (u.erase i) i : ℂ) • v (u.erase i) else 0 := rfl

theorem exteriorContract_apply (i : Fin t) (v : ExteriorVectors t V) (u : Finset (Fin t)) :
    exteriorContract i v u =
      if i ∈ u then 0 else (exteriorInsertionSign u i : ℂ) • v (insert i u) := rfl

theorem exteriorCreate_same (i : Fin t) (v : ExteriorVectors t V) :
    exteriorCreate i (exteriorCreate i v) = 0 := by
  apply PiLp.ext
  intro u
  by_cases hi : i ∈ u
  · rw [exteriorCreate_apply, ite_eq_left hi, exteriorCreate_apply, ite_eq_right (notMem_erase i u), smul_zero]
    rfl
  · rw [exteriorCreate_apply, ite_eq_right hi]
    rfl

theorem exteriorContract_create_same (i : Fin t) (v : ExteriorVectors t V) :
    exteriorContract i (exteriorCreate i v) + exteriorCreate i (exteriorContract i v) = v := by
  apply PiLp.ext
  intro u
  by_cases hi : i ∈ u
  · simp only [PiLp.add_apply, exteriorContract_apply, exteriorCreate_apply, hi, ite_true, notMem_erase,
      ite_false, zero_add, insert_erase hi, smul_smul, ← Complex.ofReal_mul, insertionSign_sq,
      Complex.ofReal_one, one_smul]
  · simp only [PiLp.add_apply, exteriorContract_apply, exteriorCreate_apply, hi, ite_false,
      mem_insert_self, ite_true, erase_insert hi, add_zero, smul_smul, ← Complex.ofReal_mul,
      insertionSign_sq, Complex.ofReal_one, one_smul]

private theorem insertionSign_exchange {i j : Fin t} (hij : i ≠ j) (s : Finset (Fin t))
    (hi : i ∉ s) (hj : j ∉ s) :
    exteriorInsertionSign (insert j s) i * exteriorInsertionSign s j =
      -(exteriorInsertionSign (insert i s) j * exteriorInsertionSign s i) := by
  rw [insertionSign_insert hj, insertionSign_insert hi]
  rcases lt_or_gt_of_ne hij with hij | hji
  · simp [hij, not_lt_of_ge hij.le, mul_comm]
  · simp [hji, not_lt_of_ge hji.le, mul_comm]

theorem exteriorCreate_anticommute {i j : Fin t} (hij : i ≠ j) (v : ExteriorVectors t V) :
    exteriorCreate i (exteriorCreate j v) = -exteriorCreate j (exteriorCreate i v) := by
  apply PiLp.ext
  intro u
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u
  · let s := (u.erase i).erase j
    have hji : j ∈ u.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
    have hij' : i ∈ u.erase j := mem_erase.mpr ⟨hij,hi⟩
    have his : i ∉ s := by simp [s]
    have hjs : j ∉ s := notMem_erase _ _
    have hsi : insert j s = u.erase i := insert_erase hji
    have hsj : insert i s = u.erase j := by
      change insert i ((u.erase i).erase j) = u.erase j
      rw [erase_right_comm, insert_erase hij']
    simp only [PiLp.neg_apply, exteriorCreate_apply, hi, hj, hji, hij', ite_true,
      smul_smul, ← Complex.ofReal_mul]
    rw [← hsi, ← hsj, erase_insert hjs, erase_insert his, insertionSign_exchange hij s his hjs,
      Complex.ofReal_neg, neg_smul]
  · simp [PiLp.neg_apply, exteriorCreate_apply, hi, hj, mem_erase]
  · simp [PiLp.neg_apply, exteriorCreate_apply, hi, hj, mem_erase]
  · simp [PiLp.neg_apply, exteriorCreate_apply, hi, hj]

private theorem insertionSign_contract_create {i j : Fin t} (hij : i ≠ j) (s : Finset (Fin t))
    (hi : i ∉ s) (hj : j ∉ s) :
    exteriorInsertionSign (insert j s) i * exteriorInsertionSign (insert i s) j =
      -(exteriorInsertionSign s j * exteriorInsertionSign s i) := by
  rw [insertionSign_insert hj, insertionSign_insert hi]
  rcases lt_or_gt_of_ne hij with hij | hji
  · simp [hij, not_lt_of_ge hij.le, mul_comm]
  · simp [hji, not_lt_of_ge hji.le, mul_comm]

theorem exteriorContract_create_anticommute {i j : Fin t} (hij : i ≠ j) (v : ExteriorVectors t V) :
    exteriorContract i (exteriorCreate j v) = -exteriorCreate j (exteriorContract i v) := by
  apply PiLp.ext
  intro u
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u
  · simp [PiLp.neg_apply, exteriorContract_apply, exteriorCreate_apply, hi, hj, mem_erase, hij]
  · simp [PiLp.neg_apply, exteriorContract_apply, exteriorCreate_apply, hi, hj]
  · let s := u.erase j
    have hji : j ∈ insert i u := mem_insert_of_mem hj
    have his : i ∉ s := fun h => hi (mem_erase.1 h).2
    have hjs : j ∉ s := notMem_erase _ _
    have he : (insert i u).erase j = insert i s := erase_insert_of_ne hij
    simp only [PiLp.neg_apply, exteriorCreate_apply, exteriorContract_apply, hi, hj, hji, ite_true, ite_false]
    change (exteriorInsertionSign u i : ℂ) • ((exteriorInsertionSign ((insert i u).erase j) j : ℂ) •
      v ((insert i u).erase j)) = -((exteriorInsertionSign s j : ℂ) •
        (if i ∈ s then 0 else (exteriorInsertionSign s i : ℂ) • v (insert i s)))
    have hu : u = insert j s := (insert_erase hj).symm
    rw [ite_eq_right his, he, hu, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, insertionSign_contract_create hij s his hjs,
      Complex.ofReal_neg, neg_smul]
  · simp [PiLp.neg_apply, exteriorContract_apply, exteriorCreate_apply, hi, hj, mem_insert, hij.symm]

private def exteriorToggle (i : Fin t) : Equiv.Perm (Finset (Fin t)) :=
  Function.Involutive.toPerm (f := fun s => if i ∈ s then s.erase i else insert i s) (fun s => by
    change (if i ∈ (if i ∈ s then s.erase i else insert i s) then
      (if i ∈ s then s.erase i else insert i s).erase i else
      insert i (if i ∈ s then s.erase i else insert i s)) = s
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, ite_eq_right (notMem_erase i s), insert_erase hi]
    · rw [ite_eq_right hi, ite_eq_left (mem_insert_self i s), erase_insert hi])

theorem exteriorCreate_inner (i : Fin t) (v w : ExteriorVectors t V) :
    ⟪exteriorCreate i v, w⟫_ℂ = ⟪v, exteriorContract i w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let f (u : Finset (Fin t)) := ⟪exteriorCreate i v u, w u⟫_ℂ
  change ∑ u, f u = _
  rw [← Equiv.sum_comp (exteriorToggle i) f]
  apply sum_congr rfl
  intro s _
  change ⟪exteriorCreate i v (if i ∈ s then s.erase i else insert i s),
    w (if i ∈ s then s.erase i else insert i s)⟫_ℂ = _
  by_cases hi : i ∈ s
  · simp [hi, exteriorCreate_apply, exteriorContract_apply]
  · simp only [hi, ite_false, exteriorCreate_apply, exteriorContract_apply, mem_insert_self, ite_true,
      erase_insert hi]
    exact (inner_smul_real_left (𝕜 := ℂ) _ _ _).trans (inner_smul_real_right (𝕜 := ℂ) _ _ _).symm

theorem exteriorCreate_adjoint [FiniteDimensional ℂ V] (i : Fin t) :
    (exteriorCreate (V := V) i).adjoint = exteriorContract i := by
  have h := (LinearMap.eq_adjoint_iff (exteriorCreate (V := V) i) (exteriorContract i)).2
    (exteriorCreate_inner i)
  rw [h, LinearMap.adjoint_adjoint]

/-- Coefficientwise application of a linear map to the exterior complex. -/
def exteriorCoeffAction (L : V →ₗ[ℂ] V) : ExteriorVectors t V →ₗ[ℂ] ExteriorVectors t V where
  toFun v := WithLp.toLp 2 (fun u => L (v u))
  map_add' v w := by
    apply PiLp.ext
    intro u
    exact map_add L (v u) (w u)
  map_smul' c v := by
    apply PiLp.ext
    intro u
    exact map_smul L c (v u)

theorem exteriorCoeffAction_apply (L : V →ₗ[ℂ] V) (v : ExteriorVectors t V) (u : Finset (Fin t)) :
    exteriorCoeffAction L v u = L (v u) := rfl

theorem exteriorCreate_coeff_commute (i : Fin t) (L : V →ₗ[ℂ] V) (v : ExteriorVectors t V) :
    exteriorCreate i (exteriorCoeffAction L v) = exteriorCoeffAction L (exteriorCreate i v) := by
  apply PiLp.ext
  intro u
  by_cases hi : i ∈ u <;> simp [exteriorCreate_apply, exteriorCoeffAction_apply, hi]

theorem exteriorContract_coeff_commute (i : Fin t) (L : V →ₗ[ℂ] V) (v : ExteriorVectors t V) :
    exteriorContract i (exteriorCoeffAction L v) = exteriorCoeffAction L (exteriorContract i v) := by
  apply PiLp.ext
  intro u
  by_cases hi : i ∈ u <;> simp [exteriorContract_apply, exteriorCoeffAction_apply, hi]

theorem exteriorCoeffAction_adjoint [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] V) :
    (exteriorCoeffAction (t := t) L).adjoint = exteriorCoeffAction L.adjoint := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).2
  intro v w
  simp only [PiLp.inner_apply, exteriorCoeffAction_apply, LinearMap.adjoint_inner_left]

theorem exteriorCreate_contract_apply {q : ℕ} (i j : Fin t) (v : ExteriorVectors t V)
    (u : ExteriorLabel t q) :
    exteriorCreate i (exteriorContract j v) u.val =
      ∑ s : ExteriorLabel t q, (exteriorExchange i j s u : ℂ) • v s.val := by
  by_cases hi : i ∈ u.val
  · rw [exteriorCreate_apply, ite_eq_left hi, exteriorContract_apply]
    by_cases hj : j ∈ u.val.erase i
    · rw [ite_eq_left hj, smul_zero]
      symm
      apply sum_eq_zero
      intro s _
      have hn : s.val.erase j ≠ u.val.erase i := fun h => notMem_erase j s.val (h ▸ hj)
      simp [exteriorExchange, hn]
    · rw [ite_eq_right hj, smul_smul, ← Complex.ofReal_mul]
      let s : ExteriorLabel t q := ⟨insert j (u.val.erase i),
        (card_insert_of_notMem hj).trans ((card_erase_add_one hi).trans u.property)⟩
      have hmem : j ∈ s.val := mem_insert_self _ _
      have herase : s.val.erase j = u.val.erase i := erase_insert hj
      rw [sum_eq_single s]
      · rw [exteriorExchange, ite_eq_left ⟨hmem,hi,herase⟩, herase]
      · intro s' _ hs
        have hn : ¬(j ∈ s'.val ∧ i ∈ u.val ∧ s'.val.erase j = u.val.erase i) := by
          rintro ⟨hj',_,he⟩
          apply hs
          apply Subtype.ext
          change s'.val = insert j (u.val.erase i)
          rw [← he, insert_erase hj']
        simp [exteriorExchange, hn]
      · simp
  · rw [exteriorCreate_apply, ite_eq_right hi]
    symm
    exact sum_eq_zero (fun s _ => by simp [exteriorExchange, hi])

theorem exteriorCreate_contract_diag_apply (i : Fin t) (v : ExteriorVectors t V) (s : Finset (Fin t)) :
    exteriorCreate i (exteriorContract i v) s = if i ∈ s then v s else 0 := by
  by_cases hi : i ∈ s
  · simp only [exteriorCreate_apply, exteriorContract_apply, hi, ite_true, notMem_erase, ite_false,
      insert_erase hi, smul_smul, ← Complex.ofReal_mul, insertionSign_sq, Complex.ofReal_one, one_smul]
  · simp only [exteriorCreate_apply, hi, ite_false]

end
end Foulkes.FixedScale.Parts
