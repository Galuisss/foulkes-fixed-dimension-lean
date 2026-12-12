import Foulkes.FixedScale.BinaryGrouping
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Foulkes.Finite MvPolynomial

namespace Foulkes.FixedScale

abbrev TailPolynomial (r : ℕ) := MvPolynomial (Fin r) ℂ

noncomputable def binaryTailPoint {r : ℕ} (x : Fin 2 → ℂ) : Fin (r+2) → TailPolynomial r :=
  binaryCoordinateJoin (fun i ↦ C (x i)) X

noncomputable def binaryTailSpecialize {r : ℕ} (x : Fin 2 → ℂ) :
    MvPolynomial (Fin (r+2)) ℤ →+* TailPolynomial r :=
  eval₂Hom (Int.castRingHom (TailPolynomial r)) (binaryTailPoint x)

noncomputable def binaryTailColorWeight {r d : ℕ} (x : Fin 2 → ℂ)
    (v : Fin (d+1)) (α : BinaryColorAlphabet r d v) : TailPolynomial r :=
  C (complexInnerWeight x α.1) * ∏ i, (X i : TailPolynomial r) ^ α.2.val i

noncomputable def binaryTailColorProduct {r d : ℕ} (x : Fin 2 → ℂ)
    (m : Fin (d+1) → ℕ) : TailPolynomial r :=
  ∏ v, completeWeight (binaryTailColorWeight x v) (m v)

noncomputable def binaryTailAlternant (r : ℕ) : TailPolynomial r :=
  MvPolynomial.map (Int.castRingHom ℂ) (stripAlternant (weightStaircase r))

noncomputable def binaryTailTerm {r d : ℕ} (x : Fin 2 → ℂ)
    (m : Fin (d+1) → ℕ) (i j : ℕ) : TailPolynomial r :=
  binaryTailAlternant r * MvPolynomial.esymm (Fin r) ℂ i *
    MvPolynomial.esymm (Fin r) ℂ j * binaryTailColorProduct x m

noncomputable def binaryHeadFactor (r i j : ℕ) (x : Fin 2 → ℂ) : ℂ :=
  (-1 : ℂ)^(i+j) * x 0^(r-i) * x 1^(r-j) * (x 0 - x 1)

private theorem binaryTailSpecialize_color {r d : ℕ} (x : Fin 2 → ℂ)
    (p : Σ v : Fin (d+1), BinaryColorAlphabet r d v) :
    binaryTailSpecialize (r := r) x (innerWeight (r+2) d ((binaryColorEquiv r d).symm p)) =
      binaryTailColorWeight x p.1 p.2 := by
  rcases p with ⟨v,a,b⟩
  unfold binaryTailSpecialize
  change
    (monomial (stripExponent (Fin.cons (a.val 0) (Fin.cons (a.val 1) b.val))) 1).eval₂
      (Int.castRingHom (TailPolynomial r)) (binaryTailPoint x) =
       binaryTailColorWeight x v (a,b)
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_pow]
  unfold binaryTailColorWeight complexInnerWeight
  rw [Fin.prod_univ_two]
  simp [Fin.prod_univ_succ, binaryTailPoint, binaryCoordinateJoin, map_mul, map_pow, mul_assoc]

theorem binaryTailSpecialize_plethysmWeight {r d n : ℕ} (x : Fin 2 → ℂ) :
    binaryTailSpecialize (r := r) x (plethysmWeight (r+2) d n) =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (d+1))) n, binaryTailColorProduct x m := by
  unfold plethysmWeight
  rw [completeWeight_map, ← completeWeight_equiv (binaryColorEquiv r d).symm]
  simp_rw [binaryTailSpecialize_color]
  exact completeWeight_sigma (κ := BinaryColorAlphabet r d) (fun p ↦ binaryTailColorWeight x p.1 p.2) n

private theorem eval₂_int_X_eq_map {r : ℕ} (p : MvPolynomial (Fin r) ℤ) :
    p.eval₂ (Int.castRingHom (TailPolynomial r)) X = MvPolynomial.map (Int.castRingHom ℂ) p := by
  have hx : MvPolynomial.map (Int.castRingHom ℂ) ∘
      (X : Fin r → MvPolynomial (Fin r) ℤ) = (X : Fin r → TailPolynomial r) := by
    funext i
    exact MvPolynomial.map_X _ i
  have he := MvPolynomial.eval₂Hom_X (Int.castRingHom (TailPolynomial r))
    (MvPolynomial.map (Int.castRingHom ℂ)) p
  rw [hx] at he
  exact he

theorem binaryTailSpecialize_weyl {r : ℕ} (x : Fin 2 → ℂ) :
    binaryTailSpecialize (r := r) x (stripAlternant (weightStaircase (r+2))) =
      ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
        C (binaryHeadFactor r i j x) * binaryTailAlternant r *
          MvPolynomial.esymm (Fin r) ℂ i * MvPolynomial.esymm (Fin r) ℂ j := by
  change (stripAlternant (weightStaircase (r+2))).eval₂ (Int.castRingHom (TailPolynomial r))
    (binaryCoordinateJoin (fun i ↦ C (x i)) X) = _
  rw [eval₂_weylAlternant_binary_elementary]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [eval₂_int_X_eq_map]
  change _ = C (binaryHeadFactor r i j x) * MvPolynomial.map (Int.castRingHom ℂ) (stripAlternant _) * _ * _
  simp only [binaryElementary, MvPolynomial.esymm, binaryHeadFactor, map_mul, map_sub, map_pow,
    map_neg, map_one]
  ring

theorem binaryTailSpecialize_weylNumerator {r d n : ℕ} (x : Fin 2 → ℂ) :
    binaryTailSpecialize (r := r) x
        (plethysmWeight (r+2) d n * stripAlternant (weightStaircase (r+2))) =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (d+1))) n,
        ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
          C (binaryHeadFactor r i j x) * binaryTailTerm x m i j := by
  rw [map_mul, binaryTailSpecialize_plethysmWeight, binaryTailSpecialize_weyl, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold binaryTailTerm
  ring

private theorem binaryTailColorWeight_homogeneous {r d : ℕ} (x : Fin 2 → ℂ)
    (v : Fin (d+1)) (α : BinaryColorAlphabet r d v) :
    (binaryTailColorWeight x v α).IsHomogeneous v.val := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin r ↦ (X i : TailPolynomial r)^α.2.val i) (fun i ↦ α.2.val i)
    (fun i _ ↦ by simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow (α.2.val i))
  rw [(Finset.mem_piAntidiag.mp α.2.property).1] at h
  simpa only [binaryTailColorWeight, zero_add] using
    (MvPolynomial.isHomogeneous_C (Fin r) (complexInnerWeight x α.1)).mul h

private theorem binaryTailColorComplete_homogeneous {r d : ℕ} (x : Fin 2 → ℂ)
    (v : Fin (d+1)) (k : ℕ) :
    (completeWeight (binaryTailColorWeight (r := r) x v) k).IsHomogeneous (v.val * k) := by
  classical
  rw [completeWeight_eq_sum_piAntidiag]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun a ↦ binaryTailColorWeight x v a ^ m a) (fun a ↦ v.val * m a)
    (fun a _ ↦ (binaryTailColorWeight_homogeneous x v a).pow (m a))
  simpa only [← Finset.mul_sum, (Finset.mem_piAntidiag.mp hm).1] using h

private theorem binaryTailElementary_homogeneous (r k : ℕ) :
    (MvPolynomial.esymm (Fin r) ℂ k).IsHomogeneous k := by
  unfold MvPolynomial.esymm
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  have h := MvPolynomial.IsHomogeneous.prod s (fun i : Fin r ↦ (X i : TailPolynomial r))
    (fun _ ↦ 1) (fun i _ ↦ MvPolynomial.isHomogeneous_X ℂ i)
  have hdegree : (∑ _i ∈ s, (1 : ℕ)) = k := by simp [(Finset.mem_powersetCard.mp hs).2]
  rwa [hdegree] at h

theorem binaryTailTerm_homogeneous {r d : ℕ} (x : Fin 2 → ℂ)
    (m : Fin (d+1) → ℕ) (i j : ℕ) :
    (binaryTailTerm (r := r) x m i j).IsHomogeneous
      ((∑ a, weightStaircase r a) + i + j + ∑ v, v.val * m v) := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v ↦ completeWeight (binaryTailColorWeight (r := r) x v) (m v)) (fun v ↦ v.val * m v)
    (fun v _ ↦ binaryTailColorComplete_homogeneous (r := r) x v (m v))
  exact ((((stripAlternant_isHomogeneous (weightStaircase r)).map (Int.castRingHom ℂ)).mul
     (binaryTailElementary_homogeneous r i)).mul (binaryTailElementary_homogeneous r j)).mul h

/-- The actual tail Weyl extraction enforces the weighted degree condition
used to index the binary hook sum. -/
theorem binaryTailCoefficient_eq_filtered_sum {r d n : ℕ} (x : Fin 2 → ℂ)
    (tail : Fin r → ℕ) :
    (binaryTailSpecialize x (plethysmWeight (r+2) d n * stripAlternant (weightStaircase (r+2)))).coeff
        (stripExponent (fun a ↦ tail a + weightStaircase r a)) =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (d+1))) n,
        ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
          if (∑ v, v.val * m v) + i + j = ∑ a, tail a then
            binaryHeadFactor r i j x *
              (binaryTailTerm x m i j).coeff (stripExponent (fun a ↦ tail a + weightStaircase r a))
          else 0 := by
  rw [binaryTailSpecialize_weylNumerator]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · rfl
  · have hzero := (binaryTailTerm_homogeneous (r := r) x m i j).coeff_eq_zero
      (d := stripExponent (fun a ↦ tail a + weightStaircase r a)) (by
        simp only [Finsupp.degree_eq_sum, stripExponent_apply, Finset.sum_add_distrib]
        omega)
    rw [hzero, mul_zero]

end Foulkes.FixedScale
