import Foulkes.Parts.ShortSource
import Foulkes.Parts.HorizontalLayers

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Foulkes.TailStability

noncomputable section

variable {t : ℕ}

private theorem tailEuler_prefix_cancel (t n : ℕ) :
    AgreeThrough Finsupp.degree n (tailEuler t * completePrefix n (fun i : Fin t => X i.succ)) 1 := by
  have h := completePrefix_agree_geomProduct (fun i : Fin t => (X i.succ : P (t + 1)))
    Finsupp.degree n (fun i => minGrade_X i.succ)
  have h' : AgreeThrough Finsupp.degree n (tailEuler t) (tailEuler t) := fun _ _ => rfl
  exact (h'.mul h).trans (tailEuler_cancel t n)

private theorem coeff_hAdams_mul_weyl_large_first (p : P (t + 1)) {D : ℕ} (hp : p.IsHomogeneous D)
    (m n : ℕ) (ν : Fin t → ℕ) (hsize : m + (∑ i, ν i) = n + D)
    (hν : (∑ i, ν i) ≤ n) (hD : (∑ i, ν i) ≤ D) :
    (hAdams (t + 1) 1 n * p * stripAlternant (weightStaircase (t + 1))).coeff
      (stripExponent (youngShifted (Fin.cons m ν))) =
    (p * tailAlternant t).coeff (stripExponent (Fin.cons (D - ∑ i, ν i) (youngShifted ν))) := by
  let μ : Fin (t + 1) → ℕ := Fin.cons m ν
  let Q := radialRegrade t p
  let Δ := tailAlternant t
  let J := ∑ i : Fin t, weightStaircase t i
  let H := ∑ i : Fin (t + 1), weightStaircase (t + 1) i
  let U := completePrefix n (fun i : Fin t => X i.succ)
  let s := stripExponent (Fin.cons D (youngShifted ν))
  have hs : shiftedReadExponent n μ = s := by
    ext i
    cases i using Fin.cases with
    | zero => simp only [shiftedReadExponent, stripExponent_apply, Fin.cons_zero, Fin.sum_univ_succ,
        μ, Fin.cons_succ, s]; omega
    | succ i => rfl
  have hm : n ≤ ∑ i, μ i := by
    rw [Fin.sum_univ_succ]
    exact hsize.symm ▸ Nat.le_add_right n D
  have hQ : MinGrade Finsupp.degree D Q := by
    rw [show Q = radialRegrade t p from rfl, radialRegrade_homogeneous hp]
    simpa only [one_mul, add_zero] using (minGrade_X (0 : Fin (t + 1))).pow D |>.mul
      (MinGrade.of_zero Finsupp.degree (rename Fin.succ (firstOne t p)))
  have hΔ := minGrade_homogeneous (tailAlternant_homogeneous t)
  have hQΔ : MinGrade Finsupp.degree (D + J) (Q * Δ) := hQ.mul hΔ
  have hread : s.degree ≤ n + (D + J) := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [s, stripExponent_apply, Fin.cons_zero, Fin.cons_succ, youngShifted, sum_add_distrib]
    omega
  change ((hAdams (t + 1) 1 n * p * stripAlternant (weightStaircase (t + 1))).coeff
    (stripExponent (youngShifted μ))) = _
  calc
    _ = (Q * Δ).coeff s := by
      rw [← coeff_radialRegrade, map_mul, map_mul, radialRegrade_hAdams_one,
        radialRegrade_staircase, radialExponent_youngShifted μ hm, hs]
      change ((X 0 ^ n * U) * Q * (X 0 ^ H * (tailEuler t * Δ))).coeff (s + Finsupp.single 0 (n + H)) = _
      rw [show (X 0 ^ n * U) * Q * (X 0 ^ H * (tailEuler t * Δ)) =
        (tailEuler t * U * (Q * Δ)) * X 0 ^ (n + H) by rw [pow_add]; ring, coeff_mul_radial_pow]
      simpa only [one_mul] using ((tailEuler_prefix_cancel t n).mul_with_minGrade hQΔ) hread
    _ = _ := by
      let w := stripExponent (Fin.cons (D - ∑ i, ν i) (youngShifted ν))
      have hw : radialExponent t w = s + Finsupp.single 0 J := by
        ext i
        cases i using Fin.cases with
        | zero =>
          rw [radialExponent_zero, Finsupp.degree_eq_sum, Fin.sum_univ_succ,
            Finsupp.add_apply, Finsupp.single_eq_same]
          simp only [w, s, stripExponent_apply, Fin.cons_zero, Fin.cons_succ, youngShifted, sum_add_distrib, J]
          omega
        | succ i =>
          simp only [radialExponent_succ, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),
            add_zero, w, s, stripExponent_apply, Fin.cons_succ]
      change _ = (p * tailAlternant t).coeff w
      symm
      rw [← coeff_radialRegrade, map_mul, radialRegrade_tailAlternant, hw]
      change (Q * (X 0 ^ J * Δ)).coeff _ = _
      rw [mul_comm (X 0 ^ J), ← mul_assoc, coeff_mul_radial_pow]

private theorem antitone_cons {u : Fin t → ℕ} (hu : Antitone u) {m : ℕ} (hm : ∀ i, u i ≤ m) :
    Antitone (Fin.cons m u) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact le_rfl
  · exact hm _
  · exact (not_le_of_gt (Fin.succ_pos _) h).elim
  · exact hu (Fin.succ_le_succ_iff.1 h)

/-- The horizontal-strip coefficient of a Schur-positive symmetric polynomial
is bounded by its tail coefficient after removing the first variable. -/
theorem coeff_hAdams_mul_weyl_le_tail_homogeneous (p : P (t + 1)) (hps : p.IsSymmetric)
    (hpp : SchurPositive p) {D : ℕ} (hp : p.IsHomogeneous D)
    (m n : ℕ) (ν : Fin t → ℕ) (hν : Antitone ν) (hhead : ∀ i, ν i ≤ m)
    (hn : n ≤ m) (hsize : m + (∑ i, ν i) = n + D) :
    (hAdams (t + 1) 1 n * p * stripAlternant (weightStaircase (t + 1))).coeff
      (stripExponent (youngShifted (Fin.cons m ν))) ≤
    (p * tailAlternant t).coeff (stripExponent (Fin.cons (m - n) (youngShifted ν))) := by
  let M := max m D
  let N := M + (∑ i, ν i) - D
  let μ : Fin (t + 1) → ℕ := Fin.cons m ν
  let μ' : Fin (t + 1) → ℕ := Fin.cons M ν
  have hM : m ≤ M := le_max_left _ _
  have hD : D ≤ M := le_max_right _ _
  have hN : M + (∑ i, ν i) = N + D := by dsimp [N]; omega
  have hν' : (∑ i, ν i) ≤ N := by dsimp [N]; omega
  have hνD : (∑ i, ν i) ≤ D := by omega
  have he := coeff_hAdams_mul_weyl_large_first p hp M N ν hN hν' hνD
  rw [show D - (∑ i, ν i) = m - n by omega] at he
  rw [← he, mul_assoc, mul_assoc, coeff_hAdams_mul_symmetric p hps μ (antitone_cons hν hhead) n,
    coeff_hAdams_mul_symmetric p hps μ' (antitone_cons hν (fun i => (hhead i).trans hM)) N]
  apply sum_le_sum
  intro e he'
  let ρ := youngUnshifted (fun i => e i)
  have hstrict := (mem_filter.1 he').2
  have hnonneg : 0 ≤ (p * stripAlternant (weightStaircase (t + 1))).coeff e := by
    have hρ := youngUnshifted_antitone _ hstrict
    have hf := hpp ρ hρ
    rw [youngShifted_unshifted _ hstrict] at hf
    have he : stripExponent (fun i => e i) = e := by ext i; exact stripExponent_apply _ _
    rwa [he] at hf
  have hHor (h : Horizontal μ ρ n) : Horizontal μ' ρ N := by
    refine ⟨h.sorted, fun i => (h.below i).trans ?_, h.interlaces, ?_⟩
    · cases i using Fin.cases
      · exact hM
      · exact le_rfl
    · have hg := h.size
      have hs : (∑ i, μ i) = m + ∑ i, ν i := Fin.sum_univ_succ μ
      have hs' : (∑ i, μ' i) = M + ∑ i, ν i := Fin.sum_univ_succ μ'
      rw [hs] at hg
      rw [hs']
      omega
  change (if Horizontal μ ρ n then _ else 0) ≤ (if Horizontal μ' ρ N then _ else 0)
  by_cases h : Horizontal μ ρ n
  · simp only [h, hHor h, ite_true, le_refl]
  · rw [ite_eq_right h]
    split <;> simp [hnonneg]

private theorem coeff_homogeneousComponent_mul {σ : Type*} (p q : MvPolynomial σ ℤ)
    (D k : ℕ) (hq : q.IsHomogeneous k) (e : σ →₀ ℕ) (he : e.degree = D + k) :
    (homogeneousComponent D p * q).coeff e = (p * q).coeff e := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro f hf
  have hd := congrArg Finsupp.degree (mem_antidiagonal.1 hf)
  rw [map_add, he] at hd
  by_cases hk : f.2.degree = k
  · rw [coeff_homogeneousComponent, ite_eq_left (by omega : f.1.degree = D)]
  · rw [hq.coeff_eq_zero hk, mul_zero, mul_zero]

theorem homogeneousComponent_symmetric (p : P t) (hp : p.IsSymmetric) (D : ℕ) :
    (homogeneousComponent D p).IsSymmetric := by
  intro σ
  ext e
  let d := Finsupp.mapDomain σ.symm e
  have he : Finsupp.mapDomain σ d = e := by
    ext i
    simp only [d, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  have h := coeff_rename_mapDomain σ σ.injective p d
  rw [hp σ] at h
  rw [← he, coeff_rename_mapDomain σ σ.injective, coeff_homogeneousComponent, coeff_homogeneousComponent,
    Finsupp.degree_mapDomain, h]
  rw [he]

private theorem SchurPositive.homogeneousComponent {p : P t} (hp : SchurPositive p) (D : ℕ) :
    SchurPositive (homogeneousComponent D p) := by
  intro l hl
  let J := ∑ i : Fin t, weightStaircase t i
  have hd : (stripExponent (youngShifted l)).degree = (∑ i, l i) + J := by
    simp only [Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib, J]
  by_cases h : (∑ i, l i) = D
  · rw [coeff_homogeneousComponent_mul _ _ D J (stripAlternant_isHomogeneous _) _ (hd.trans (by rw [h]))]
    exact hp l hl
  · rw [((homogeneousComponent_isHomogeneous D p).mul
      (stripAlternant_isHomogeneous (weightStaircase t))).coeff_eq_zero (by rw [hd]; omega)]

private theorem hAdams_one_homogeneous (t n : ℕ) : (hAdams t 1 n).IsHomogeneous n := by
  rw [← plethysmWeight_one_inner]
  simpa only [one_mul] using plethysmWeight_isHomogeneous t 1 n

/-- The branch bound applies to arbitrary symmetric Schur-positive polynomials. -/
theorem coeff_hAdams_mul_weyl_le_tail (p : P (t + 1)) (hps : p.IsSymmetric) (hpp : SchurPositive p)
    (m n : ℕ) (ν : Fin t → ℕ) (hν : Antitone ν) (hhead : ∀ i, ν i ≤ m) (hn : n ≤ m) :
    (hAdams (t + 1) 1 n * p * stripAlternant (weightStaircase (t + 1))).coeff
      (stripExponent (youngShifted (Fin.cons m ν))) ≤
    (p * tailAlternant t).coeff (stripExponent (Fin.cons (m - n) (youngShifted ν))) := by
  let D := m - n + ∑ i, ν i
  let H := ∑ i : Fin (t + 1), weightStaircase (t + 1) i
  let J := ∑ i : Fin t, weightStaircase t i
  let a := hAdams (t + 1) 1 n
  let Δ := stripAlternant (weightStaircase (t + 1))
  let w := stripExponent (youngShifted (Fin.cons m ν))
  let u := stripExponent (Fin.cons (m - n) (youngShifted ν))
  let q := homogeneousComponent D p
  have hsize : m + (∑ i, ν i) = n + D := by dsimp [D]; omega
  have hw : w.degree = D + (n + H) := by
    simp only [w, Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib]
    rw [Fin.sum_univ_succ (Fin.cons m ν)]
    change m + (∑ i, ν i) + H = _
    omega
  have hu : u.degree = D + J := by
    simp only [u, Finsupp.degree_eq_sum, Fin.sum_univ_succ, stripExponent_apply, Fin.cons_zero,
      Fin.cons_succ, youngShifted, sum_add_distrib, D, J]
    ac_rfl
  have ha : (a * Δ).IsHomogeneous (n + H) :=
    (hAdams_one_homogeneous _ _).mul (stripAlternant_isHomogeneous _)
  change (a * p * Δ).coeff w ≤ (p * tailAlternant t).coeff u
  have hb := coeff_hAdams_mul_weyl_le_tail_homogeneous q (homogeneousComponent_symmetric p hps D)
    (hpp.homogeneousComponent D) (homogeneousComponent_isHomogeneous _ _) m n ν hν hhead hn hsize
  change (a * q * Δ).coeff w ≤ (q * tailAlternant t).coeff u at hb
  rw [mul_comm a q, mul_assoc,
    coeff_homogeneousComponent_mul p _ D (n + H) ha w hw,
    coeff_homogeneousComponent_mul p _ D J (tailAlternant_homogeneous t) u hu,
    ← mul_assoc, mul_comm p a] at hb
  exact hb

theorem E_isSymmetric (t B : ℕ) : (E t B).IsSymmetric := by
  intro σ
  simp only [E, map_sum, fun j => nonSingletons_coeff_isSymmetric t B j σ]

theorem E_mem_orbitSums (t B : ℕ) : E t B ∈ orbitSums t := by
  unfold E nonSingletons
  apply sum_mem
  intro j _
  rw [coeff_shellProduct t j (fun i => i + 2)]
  exact sum_mem (fun k _ => prod_mem (fun i _ =>
    (IsOrbitPolynomial.plethysm t (i + 2) (k i)).mem_orbitSums))

/-- The unrestricted first source shell is bounded by the common tail term. -/
theorem coeff_hAdams_mul_E_le_commonTerm {r : ℕ} (x : Configuration r) (j : ℕ) (hm : j < x.second) :
    ((hAdams (r + 2) 1 (j + 1) * E (r + 2) x.tailSize * stripAlternant (weightStaircase (r + 2))).coeff
      (stripExponent (youngShifted (fun i => x.rows i.succ))) : ℝ) ≤ commonTerm x j := by
  let ν : Fin (r + 1) → ℕ := fun i => x.rows i.succ.succ
  have hν : Antitone ν := fun _ _ h => x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr h))
  have hhead (i : Fin (r + 1)) : ν i ≤ x.second := x.le_second i.succ
  have he := coeff_hAdams_mul_weyl_le_tail (E (r + 2) x.tailSize)
    (E_isSymmetric _ _) (schurPositive_of_mem_orbitSums (E_mem_orbitSums _ _))
    x.second (j + 1) ν hν hhead (by omega)
  have H : (Fin.cons x.second ν : Fin (r + 2) → ℕ) = fun i => x.rows i.succ := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [H] at he
  unfold commonTerm shiftTerm
  change ((hAdams (r + 2) 1 (j + 1) * E (r + 2) x.tailSize *
      stripAlternant (weightStaircase (r + 2))).coeff (stripExponent (youngShifted (fun i => x.rows i.succ))) : ℝ) ≤
    ((E (r + 2) x.tailSize * tailAlternant (r + 1)).coeff
      (stripExponent (Fin.cons (x.second - (j + 1)) (youngShifted ν))) : ℝ)
  exact_mod_cast he

end
end Foulkes.FixedScale.Parts
