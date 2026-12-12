import Foulkes.Parts.HighestRowChart

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {n d t : ℕ}

theorem chartExponent_apply (w : PositionColourings (Fin n × Fin d) (Fin (t + 1)))
    (i : Fin n) (j : Fin t) :
    chartExponent w (i,j) = colouringContent (fun p : Fin d => w (i,p)) j.succ := by
  let F (a : Fin n) (b : Fin d) : ℕ := chartLetterExponent a (w (a,b)) (i,j)
  rw [chartExponent, Finsupp.finsetSum_apply]
  change (∑ p : Fin n × Fin d, F p.1 p.2) = _
  rw [Fintype.sum_prod_type' (f := F), sum_eq_single i]
  · rw [colouringContent_count]
    apply sum_congr rfl
    intro p _
    cases h : w (i,p) using Fin.cases
    · simp [F, h, chartLetterExponent, (Fin.succ_ne_zero j).symm]
    · simp [F, h, chartLetterExponent, Finsupp.single_apply, eq_comm]
  · intro a _ ha
    apply sum_eq_zero
    intro p _
    cases h : w (a,p) using Fin.cases <;> simp [F, h, chartLetterExponent, ha]
  · simp

private theorem rowContent_eq_of_chartExponent_eq
    (u w : PositionColourings (Fin n × Fin d) (Fin (t + 1)))
    (h : chartExponent u = chartExponent w) (i : Fin n) :
    colouringContent (fun p : Fin d => u (i,p)) = colouringContent (fun p : Fin d => w (i,p)) := by
  let a := colouringContent (fun p : Fin d => u (i,p))
  let b := colouringContent (fun p : Fin d => w (i,p))
  have he (j : Fin t) : a j.succ = b j.succ := by
    dsimp only [a,b]
    rw [← chartExponent_apply u, ← chartExponent_apply w, h]
  have hs : (∑ j, a j) = ∑ j, b j :=
    (colouringContent_total (fun p : Fin d => u (i,p))).trans
      (colouringContent_total (fun p : Fin d => w (i,p))).symm
  change a = b
  funext j
  cases j using Fin.cases
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_congr rfl (fun j _ => he j)] at hs
    exact Nat.add_right_cancel hs
  · exact he _

theorem exists_gridInnerPerm_of_chartExponent_eq {l : Fin (t + 1) → ℕ}
    (u w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l)
    (h : chartExponent u.val = chartExponent w.val) :
    ∃ τ : Fin n → Equiv.Perm (Fin d), gridInnerPerm τ • u = w := by
  have hcard (i : Fin n) (c : Fin (t + 1)) : Fintype.card {p : Fin d // u.val (i,p) = c} =
      Fintype.card {p : Fin d // w.val (i,p) = c} := by
    have he := congrFun (rowContent_eq_of_chartExponent_eq u.val w.val h i) c
    simpa only [colouringContent, Nat.card_eq_fintype_card] using he
  let E (i : Fin n) (c : Fin (t + 1)) := Fintype.equivOfCardEq (hcard i c)
  let τ (i : Fin n) : Equiv.Perm (Fin d) := Equiv.ofFiberEquiv (E i)
  refine ⟨τ,Subtype.ext (funext fun p => ?_)⟩
  change u.val (p.1,(τ p.1).symm p.2) = w.val p
  have he := Equiv.ofFiberEquiv_map (E p.1) ((τ p.1).symm p.2)
  exact (by simpa only [τ, Equiv.apply_symm_apply] using he.symm)

theorem wordRowChart_gridInnerPerm (τ : Fin n → Equiv.Perm (Fin d))
    (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :
    wordRowChart (gridInnerPerm τ • w) = wordRowChart w := by
  rw [wordRowChart_eq_monomial, wordRowChart_eq_monomial]
  congr 2
  ext ⟨i,j⟩
  rw [chartExponent_apply, chartExponent_apply]
  exact colouringContent_smul (τ i) (fun h : Fin d => w (i,h)) j.succ

theorem rowChart_gridInnerPerm {l : Fin (t + 1) → ℕ}
    (τ : Fin n → Equiv.Perm (Fin d)) (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ) :
    rowChart n d l (Y (Fin n × Fin d) l (gridInnerPerm τ) v) = rowChart n d l v := by
  have h : (rowChart n d l).comp (Y (Fin n × Fin d) l (gridInnerPerm τ)) = rowChart n d l := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext
    intro c
    change rowChart n d l (Y (Fin n × Fin d) l (gridInnerPerm τ) (Finsupp.single w c)) =
      rowChart n d l (Finsupp.single w c)
    rw [permutationRep_single]
    simp only [rowChart, Finsupp.linearCombination_single]
    change c • wordRowChart (gridInnerPerm τ • w.val) = c • wordRowChart w.val
    rw [wordRowChart_gridInnerPerm]
  exact LinearMap.congr_fun h v

/-- The row chart is injective on vectors invariant under permutations within each row. -/
theorem rowChart_ne_zero_of_innerInvariant {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ)
    (hfix : ∀ τ : Fin n → Equiv.Perm (Fin d), Y (Fin n × Fin d) l (gridInnerPerm τ) v = v)
    (hv : v ≠ 0) : rowChart n d l v ≠ 0 := by
  obtain ⟨w,hw⟩ : ∃ w, v w ≠ 0 := by
    by_contra! h
    exact hv (Finsupp.ext h)
  have he (u) (hu : chartExponent u.val = chartExponent w.val) : v u = v w := by
    obtain ⟨τ,rfl⟩ := exists_gridInnerPerm_of_chartExponent_eq w u hu.symm
    let g := gridInnerPerm τ
    have h := congrArg (fun f : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ => f (g • w)) (hfix τ)
    change Finsupp.mapDomain (g • ·) v (g • w) = v (g • w) at h
    rwa [Finsupp.mapDomain_apply_of_injective (MulAction.injective g), eq_comm] at h
  intro hz
  have h := congrArg (fun p : RowPolynomial ℂ n t => p.coeff (chartExponent w.val)) hz
  rw [rowChart_apply, coeff_sum] at h
  simp only [wordRowChart_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at h
  have hf (u : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l) :
      (if chartExponent u.val = chartExponent w.val then v u else 0) =
        if chartExponent u.val = chartExponent w.val then v w else 0 := by
    split_ifs with hu
    · exact he u hu
    · rfl
  simp_rw [hf, ← sum_filter] at h
  rw [sum_const, nsmul_eq_mul] at h
  have hc : 0 < (univ.filter (fun u : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l =>
      chartExponent u.val = chartExponent w.val)).card := card_pos.mpr ⟨w,by simp⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') hw h

end
end Foulkes.FixedScale.Parts
