import Foulkes.FixedScale.BinaryActualMatching
import Foulkes.Finite.YoungOrthogonality

open Foulkes.Finite MvPolynomial
open scoped BigOperators

namespace Foulkes.FixedScale

theorem rectangularCauchyCoefficient_map {R S κ : Type*} [CommRing R] [CommRing S]
    [Fintype κ] {s : ℕ} (f : R →+* S) (y : κ → R) (l : Fin s → ℕ) :
    f (rectangularCauchyCoefficient y l) = rectangularCauchyCoefficient (fun i ↦ f (y i)) l := by
  unfold rectangularCauchyCoefficient
  rw [RingHom.map_det]
  congr 1
  ext i j
  change f (if weightStaircase s i ≤ l j then completeWeight y (l j-weightStaircase s i) else 0) =
    if weightStaircase s i ≤ l j then completeWeight (fun t ↦ f (y t)) (l j-weightStaircase s i) else 0
  split_ifs
  · exact completeWeight_map f y _
  · exact map_zero _

theorem coeff_rectangularCauchy_X_alternant_int {s n : ℕ} (l k : Fin s → ℕ)
    (hl : StrictAnti l) (hk : StrictAnti k)
    (hls : (∑ i, l i) = n+∑ i, weightStaircase s i)
    (hks : (∑ i, k i) = n+∑ i, weightStaircase s i) :
    ((stripAlternant (weightStaircase s)) *
      rectangularCauchyCoefficient (X : Fin s → MvPolynomial (Fin s) ℤ) l).coeff (stripExponent k) =
    if l = k then 1 else 0 := by
  have he := youngCauchy_bicoeff s n l k hl hk (by
    rwa [youngVandermondeDegree_eq_staircase_sum])
  rw [youngVandermonde_product_desc,youngDescendingVandermonde_X,youngDescendingVandermonde_C_X] at he
  have hmap : MvPolynomial.map MvPolynomial.C (stripAlternant (weightStaircase s)) =
      MvPolynomial.map (Int.castRingHom (MvPolynomial (Fin s) ℤ)) (stripAlternant (weightStaircase s)) := by
    congr 1
  have hPair : completeWeight (fun a : Fin s × Fin s ↦ youngPairWeight a.1 a.2) n =
      cauchyPairPolynomial s n (X : Fin s → MvPolynomial (Fin s) ℤ) := by
    simp [cauchyPairPolynomial]
  rw [hmap,hPair] at he
  unfold youngBicoeff at he
  rw [show MvPolynomial.map (Int.castRingHom (MvPolynomial (Fin s) ℤ))
      (stripAlternant (weightStaircase s)) * C (stripAlternant (weightStaircase s)) *
      cauchyPairPolynomial s n (X : Fin s → MvPolynomial (Fin s) ℤ) =
      C (stripAlternant (weightStaircase s)) *
        (cauchyPairPolynomial s n (X : Fin s → MvPolynomial (Fin s) ℤ) *
        MvPolynomial.map (Int.castRingHom (MvPolynomial (Fin s) ℤ))
          (stripAlternant (weightStaircase s))) by ring,
    MvPolynomial.coeff_C_mul, coeff_cauchyPairAlternant_rectangular_ring _ _ hls] at he
  exact he

theorem coeff_rectangularCauchy_X_alternant_complex {s n : ℕ} (l k : Fin s → ℕ)
    (hl : StrictAnti l) (hk : StrictAnti k)
    (hls : (∑ i, l i) = n+∑ i, weightStaircase s i)
    (hks : (∑ i, k i) = n+∑ i, weightStaircase s i) :
    ((binaryTailAlternant s) *
      rectangularCauchyCoefficient (X : Fin s → MvPolynomial (Fin s) ℂ) l).coeff (stripExponent k) =
    if l = k then 1 else 0 := by
  have he := congrArg (fun z : ℤ ↦ (z : ℂ))
    (coeff_rectangularCauchy_X_alternant_int l k hl hk hls hks)
  change (Int.castRingHom ℂ) _ = _ at he
  rw [← MvPolynomial.coeff_map, map_mul, rectangularCauchyCoefficient_map] at he
  simp only [binaryTailAlternant,MvPolynomial.map_X] at he ⊢
  split_ifs with hen <;> simpa [hen] using he

private def degreeOneWeight {s : ℕ} (i : Fin s) : InnerWeights s 1 :=
  ⟨fun j ↦ if j=i then 1 else 0,Finset.mem_piAntidiag.mpr ⟨by simp,fun _ _ ↦ Finset.mem_univ _⟩⟩

private theorem degreeOneWeight_bijective (s : ℕ) : Function.Bijective (degreeOneWeight (s := s)) := by
  constructor
  · intro i j he
    have h := congrArg (fun a : InnerWeights s 1 ↦ a.val i) he
    by_contra! hne
    simp [degreeOneWeight,hne] at h
  · intro a
    have hsum : (∑ i, a.val i) = 1 := (Finset.mem_piAntidiag.mp a.property).1
    have hpos : ∃ i, 0 < a.val i := by
      by_contra! h
      have hz : ∑ i, a.val i = 0 := Finset.sum_eq_zero (fun i _ ↦ Nat.eq_zero_of_le_zero (h i))
      omega
    obtain ⟨i,hi⟩ := hpos
    have hi₁ : a.val i ≤ 1 :=
      (Finset.single_le_sum (f := a.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
    have he₁ : a.val i = 1 := by omega
    refine ⟨i,Subtype.ext (funext fun j ↦ ?_)⟩
    change (if j=i then 1 else 0) = a.val j
    by_cases hj : j = i
    · simp [hj,he₁]
    · have ht := Finset.sum_erase_add Finset.univ a.val (Finset.mem_univ i)
      rw [he₁,hsum] at ht
      have hz : ∑ k ∈ (Finset.univ : Finset (Fin s)).erase i, a.val k = 0 := by omega
      have hle := Finset.single_le_sum (f := a.val) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      simp [hj,Nat.eq_zero_of_le_zero (hle.trans_eq hz)]

private noncomputable def degreeOneWeightEquiv (s : ℕ) : Fin s ≃ InnerWeights s 1 :=
  Equiv.ofBijective degreeOneWeight (degreeOneWeight_bijective s)

theorem binaryTailCauchyCoefficient_degree_one {r s : ℕ} (l : Fin s → ℕ) :
    binaryTailCauchyCoefficient (r := r) (v := 1) l =
      rectangularCauchyCoefficient (X : Fin r → MvPolynomial (Fin r) ℂ) l := by
  change rectangularCauchyCoefficient (binaryTailAlphabet r 1) l = _
  have he : (fun i ↦ binaryTailAlphabet r 1 (degreeOneWeightEquiv r i)) =
      (X : Fin r → MvPolynomial (Fin r) ℂ) := by
    funext i
    change (∏ j, (X j : TailPolynomial r)^(if j=i then 1 else 0)) = _
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      simp [hj]
  unfold rectangularCauchyCoefficient
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply]
  split_ifs
  · rw [← he]
    exact (completeWeight_equiv (degreeOneWeightEquiv r) (binaryTailAlphabet r 1) _).symm
  · rfl

theorem binaryPrincipalTail_delta_square {s n : ℕ} {rows tail : Fin s → ℕ}
    (hrows : Antitone rows) (htail : Antitone tail)
    (hs : (∑ i, rows i) = n) (ht : (∑ i, tail i) = n) :
    (binaryTailAlternant s *
      binaryTailCauchyCoefficient (r := s) (v := 1) (binaryShiftedPartition rows)).coeff
      (stripExponent (binaryShiftedPartition tail)) = if rows = tail then 1 else 0 := by
  rw [binaryTailCauchyCoefficient_degree_one,
    coeff_rectangularCauchy_X_alternant_complex (n := n) _ _
      (binaryShiftedPartition_strictAnti hrows) (binaryShiftedPartition_strictAnti htail)]
  · have he : binaryShiftedPartition rows = binaryShiftedPartition tail ↔ rows = tail := by
      constructor
      · intro h
        have hm := congrArg binaryUnshiftPartition h
        simpa only [binaryUnshiftPartition_shift] using hm
      · exact congrArg binaryShiftedPartition
    simp [he]
  · simp only [binaryShiftedPartition,Finset.sum_add_distrib,hs]
  · simp only [binaryShiftedPartition,Finset.sum_add_distrib,ht]

private theorem dropLast_rectangularCauchy_X {r s : ℕ} (l : Fin s → ℕ) :
    dropLast r (rectangularCauchyCoefficient (X : Fin (r+1) → MvPolynomial (Fin (r+1)) ℤ) l) =
      rectangularCauchyCoefficient (X : Fin r → MvPolynomial (Fin r) ℤ) l := by
  have he (n : ℕ) :
      completeWeight (fun j : Fin (r+1) ↦ dropLast r (X j)) n =
        completeWeight (X : Fin r → MvPolynomial (Fin r) ℤ) n := by
    unfold completeWeight completeSeries
    rw [Fin.prod_univ_castSucc (fun j : Fin (r+1) ↦ weightGeom (dropLast r (X j)))]
    have h0 : weightGeom (0 : MvPolynomial (Fin r) ℤ) = 1 := by
      apply PowerSeries.ext
      intro k
      cases k <;> simp
    simp only [dropLast_X_cast,dropLast_X_last,h0,mul_one]
  change (dropLast r).toRingHom (rectangularCauchyCoefficient _ l) = _
  rw [rectangularCauchyCoefficient_map]
  unfold rectangularCauchyCoefficient
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply]
  split_ifs
  · exact he _
  · rfl

private theorem coeff_alternant_snoc_zero_int {r : ℕ}
    (p : MvPolynomial (Fin (r+1)) ℤ) (tail : Fin r → ℕ) :
    (stripAlternant (weightStaircase (r+1))*p).coeff
      (stripExponent (binaryShiftedPartition (Fin.snoc tail 0))) =
    (stripAlternant (weightStaircase r)*dropLast r p).coeff
      (stripExponent (binaryShiftedPartition tail)) := by
  let v := stripExponent (binaryShiftedPartition tail)
  let u := stripExponent (fun _ : Fin r ↦ 1)
  have he : stripExponent (binaryShiftedPartition (Fin.snoc tail 0)) =
      Finsupp.mapDomain Fin.castSucc (u+v) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨j,he⟩
        exact Fin.castSucc_ne_last j he)]
      simp [binaryShiftedPartition,weightStaircase]
    · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective r)]
      simp only [binaryShiftedPartition_snoc_zero,stripExponent_apply,Fin.snoc_castSucc,
        Finsupp.add_apply,u,v]
      omega
  rw [he, ← coeff_killCompl (Fin.castSucc_injective r)]
  change (dropLast r (_*_)).coeff (u+v) = _
  rw [map_mul,dropLast_staircase,mul_assoc,coeff_monomial_mul,one_mul]

private theorem coeff_rectangularCauchy_X_pad_tail_int {r s t : ℕ} (hrt : r ≤ t)
    (l : Fin s → ℕ) (tail : Fin r → ℕ) :
    (stripAlternant (weightStaircase t) *
      rectangularCauchyCoefficient (X : Fin t → MvPolynomial (Fin t) ℤ) l).coeff
      (stripExponent (binaryShiftedPartition (binaryPadPartitionTo tail t))) =
    (stripAlternant (weightStaircase r) *
      rectangularCauchyCoefficient (X : Fin r → MvPolynomial (Fin r) ℤ) l).coeff
      (stripExponent (binaryShiftedPartition tail)) := by
  induction t,hrt using Nat.le_induction with
  | base => rw [binaryPadPartitionTo_self]
  | succ t ht ih => rw [binaryPadPartitionTo_succ ht, coeff_alternant_snoc_zero_int,
      dropLast_rectangularCauchy_X, ih]

theorem coeff_rectangularCauchy_X_pad_tail {r s t : ℕ} (hrt : r ≤ t)
    (l : Fin s → ℕ) (tail : Fin r → ℕ) :
    (binaryTailAlternant t * rectangularCauchyCoefficient (X : Fin t → TailPolynomial t) l).coeff
      (stripExponent (binaryShiftedPartition (binaryPadPartitionTo tail t))) =
    (binaryTailAlternant r * rectangularCauchyCoefficient (X : Fin r → TailPolynomial r) l).coeff
      (stripExponent (binaryShiftedPartition tail)) := by
  have he := congrArg (fun z : ℤ ↦ (z : ℂ)) (coeff_rectangularCauchy_X_pad_tail_int hrt l tail)
  change (Int.castRingHom ℂ) _ = (Int.castRingHom ℂ) _ at he
  rw [← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map, map_mul,map_mul,
    rectangularCauchyCoefficient_map,rectangularCauchyCoefficient_map] at he
  simpa only [binaryTailAlternant,MvPolynomial.map_X] using he

/-- A single degree-one color contributes exactly its indicated tail
Schur label, even when the two alphabets have different ranks. -/
theorem binaryPrincipalTail_delta {r s n : ℕ} {rows : Fin s → ℕ} {tail : Fin r → ℕ}
    (hrows : Antitone rows) (htail : Antitone tail)
    (hs : (∑ i, rows i) = n) (ht : (∑ i, tail i) = n) :
    (binaryTailAlternant r *
      binaryTailCauchyCoefficient (r := r) (v := 1) (binaryShiftedPartition rows)).coeff
      (stripExponent (binaryShiftedPartition tail)) =
      if binaryPadPartitionTo rows (max r s) = binaryPadPartitionTo tail (max r s) then 1 else 0 := by
  let R := max r s
  have hr : r ≤ R := le_max_left _ _
  have hs' : s ≤ R := le_max_right _ _
  have hh := binaryPrincipalTail_delta_square (n := n)
    (binaryPadPartitionTo_antitone (s := R) hrows) (binaryPadPartitionTo_antitone (s := R) htail)
    ((binaryPadPartitionTo_sum hs' rows).trans hs) ((binaryPadPartitionTo_sum hr tail).trans ht)
  rw [binaryPadPartitionTo_tail_coefficient hs', binaryTailCauchyCoefficient_degree_one,
    coeff_rectangularCauchy_X_pad_tail hr] at hh
  rwa [← binaryTailCauchyCoefficient_degree_one] at hh

theorem binaryCommonTailCoefficient_one_color {r K : ℕ} (hK : 0 < K)
    {tail : Fin r → ℕ} (htail : Antitone tail) (ht : ∑ i, tail i = K)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K 0 0)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hother : ∀ v, 0 < v.val → m v = 0) :
    let _ : NeZero K := ⟨hK.ne'⟩
    binaryCommonTailCoefficient tail 0 0 rows =
      if binaryPadPartitionTo (rows 0) (max r K) = binaryPadPartitionTo tail (max r K)
        then 1 else 0 := by
  let _ : NeZero K := ⟨hK.ne'⟩
  have hF (v : Fin K) (hv : v ≠ 0) :
      binaryTailCauchyCoefficient (r := r) (v := v.val+1) (binaryShiftedPartition (rows v)) = 1 := by
    have hvnat : 0 < v.val := Nat.pos_of_ne_zero (fun he ↦ hv (Fin.ext he))
    obtain ⟨hs,ha⟩ := binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)
    rw [hother v hvnat] at hs
    have hzero : rows v = fun _ ↦ 0 := funext fun i ↦
      binaryPartition_row_eq_zero_of_size ha hs i (Nat.zero_le _)
    rw [hzero,show binaryShiftedPartition (fun _ : Fin K ↦ 0) = weightStaircase K from
      funext fun _ ↦ Nat.zero_add _,binaryTailCauchyCoefficient_staircase]
  have hm₀ : m 0 = K := by
    have hw := (Finset.mem_filter.mp hm).2
    simp only [binaryWeightedCounts,Nat.add_zero] at hw
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)] at hw
    · simpa using hw
    · intro v _ hv
      rw [hother v (Nat.pos_of_ne_zero (fun he ↦ hv (Fin.ext he))),mul_zero]
  unfold binaryCommonTailCoefficient binaryCommonTailFactor
  simp only [esymm_zero,mul_one]
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _) (fun v _ hv ↦ hF v hv)]
  obtain ⟨hs,ha⟩ := binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows (0 : Fin K))
  exact binaryPrincipalTail_delta ha htail (hs.trans hm₀) ht

theorem binaryPrincipal_matched_displacement_pos {r K : ℕ} (hK : 0 < K)
    {tail : Fin (r+1) → ℕ} (htail : Antitone tail) (ht : ∑ i, tail i = K)
    (ht₀ : 2 ≤ tail 0) {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K 0 0)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hlong : 9*K ≤ 10*(∑ v, m v)) (hc : binaryCommonTailCoefficient tail 0 0 rows ≠ 0) :
    0 < ∑ s : BinaryCommonCells rows, (((binaryCommonRowMajor hrows s).val : ℝ)-binaryCommonCellShift s) := by
  let _ : NeZero K := ⟨hK.ne'⟩
  apply Finset.sum_pos' (fun s _ ↦ sub_nonneg.mpr (binaryCommonRowMajor_shift_le hK hm hrows hlong s).1)
  by_cases hother : ∃ v, 0 < v.val ∧ 0 < m v
  · obtain ⟨v,hv,hvm⟩ := hother
    have hs := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).1
    have hn : ∃ i, 0 < rows v i := by
      by_contra! h
      have he : (∑ i, rows v i) = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
      exact (lt_irrefl 0) (by simpa only [← hs,he] using hvm)
    obtain ⟨i,hi⟩ := hn
    let s : BinaryCommonCells rows := ⟨v,i,⟨0,hi⟩⟩
    exact ⟨s,Finset.mem_univ _,sub_pos.mpr ((binaryCommonRowMajor_shift_le hK hm hrows hlong s).2 hv)⟩
  · have hn (v : Fin K) (hv : 0 < v.val) : m v = 0 := by
      by_contra! he
      exact hother ⟨v,hv,Nat.pos_of_ne_zero he⟩
    have he := binaryCommonTailCoefficient_one_color hK htail ht hm hrows hn
    have hpad : binaryPadPartitionTo (rows 0) (max (r+1) K) =
        binaryPadPartitionTo tail (max (r+1) K) := by
      by_contra! hd
      exact hc (he.trans (ite_eq_right hd))
    let k : Fin (max (r+1) K) := ⟨0,(Nat.zero_lt_succ r).trans_le (le_max_left _ _)⟩
    have hrows0 : rows 0 0 = tail 0 := by
      have hh := congrFun hpad k
      change binaryPadPartitionTo (rows 0) (max (r+1) K) k =
        binaryPadPartitionTo tail (max (r+1) K) k at hh
      have hzK : (⟨0,hK⟩ : Fin K) = 0 := Fin.ext (by simp)
      have hzR : (⟨0,Nat.zero_lt_succ r⟩ : Fin (r+1)) = 0 := Fin.ext (by simp)
      simpa only [binaryPadPartitionTo,k,dite_eq_left hK,dite_eq_left (Nat.zero_lt_succ r),hzK,hzR] using hh
    let s : BinaryCommonCells rows := ⟨0,0,⟨1,by omega⟩⟩
    exact ⟨s,Finset.mem_univ _,sub_pos.mpr (binaryCommonRowMajor_first_strict hrows s rfl
      (show 0 < (1 : ℕ) by decide))⟩

/-- Every actual principal term of nonzero weight has strictly positive
target minus source at the real contour point. -/
theorem binaryPrincipal_real_factor_strict {r K a b : ℕ} (hK : 0 < K)
    (ha : 2*K ≤ a) (hab : a < b)
    {tail : Fin (r+1) → ℕ} (htail : Antitone tail) (ht : ∑ i, tail i = K)
    (ht₀ : 2 ≤ tail 0) {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K 0 0)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hlong : 9*K ≤ 10*(∑ v, m v)) (hc : binaryCommonTailCoefficient tail 0 0 rows ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) :
    (binaryGroupedHeadFactor (binaryHeadOnContour β 0)
      (binaryExtendCounts b a m) (binaryExtendShapes b rows)).re <
    (binaryGroupedHeadFactor (binaryHeadOnContour β 0)
      (binaryExtendCounts a b m) (binaryExtendShapes a rows)).re := by
  have hmK : binaryWeightedCounts m = K := by simpa using (Finset.mem_filter.mp hm).2
  have hla : (∑ v, m v) ≤ a := (binaryWeightedCounts_ge_total m).trans (by omega)
  exact binaryCommonGroupedHeadFactor_strict_of_matching ha hab hrows hla
    (binaryCommonRowMajor hrows) (fun s ↦ (binaryCommonRowMajor_shift_le hK hm hrows hlong s).1)
    (binaryPrincipal_matched_displacement_pos hK htail ht ht₀ hm hrows hlong hc) hβ

/-- The all-degree-one principal configuration always occurs with
coefficient one in the actual common expansion. -/
theorem binaryPrincipal_base_exists {r K : ℕ} (hK : 0 < K)
    {tail : Fin r → ℕ} (htail : Antitone tail) (ht : ∑ i, tail i = K) :
    ∃ m ∈ binarySmallCountSet K 0 0, ∃ rows ∈ binarySmallShapeSet m,
      (∑ v, m v) = K ∧ binaryCommonTailCoefficient tail 0 0 rows = 1 := by
  classical
  let _ : NeZero K := ⟨hK.ne'⟩
  let m (v : Fin K) := if v = 0 then K else 0
  let f := binaryPadPartitionTo tail K
  let rows (v : Fin K) : Fin K → ℕ := if v = 0 then f else (fun _ ↦ 0)
  have hm : m ∈ binarySmallCountSet K 0 0 := by
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun v ↦ Finset.mem_range.mpr ?_),?_⟩
    · dsimp only [m]
      split_ifs <;> omega
    · simp only [binaryWeightedCounts,Nat.add_zero]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
      · simp [m]
      · intro v _ hv
        simp [m,hv]
  have hpad :
      binaryPadPartitionTo f (max r K) = binaryPadPartitionTo tail (max r K) := by
    funext i
    dsimp only [f,binaryPadPartitionTo]
    by_cases hi : i.val < K
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      split_ifs with hj
      · symm
        exact binaryPartition_row_eq_zero_of_size htail ht ⟨i.val,hj⟩ (Nat.le_of_not_gt hi)
      · rfl
  have hfsize : (∑ i, f i) = K := by
    rw [← binaryPadPartitionTo_sum (le_max_right r K),hpad,binaryPadPartitionTo_sum (le_max_left r K),ht]
  have hrows : rows ∈ binarySmallShapeSet m := by
    apply Fintype.mem_piFinset.mpr
    intro v
    rw [binaryPartitionSet_mem_iff]
    by_cases hv : v=0
    · simpa only [rows,m,ite_eq_left hv] using
        And.intro hfsize (binaryPadPartitionTo_antitone (s := K) htail)
    · exact ⟨by simp [rows,m,hv],by simpa only [rows,ite_eq_right hv] using
        (antitone_const : Antitone (fun _ : Fin K ↦ (0 : ℕ)))⟩
  refine ⟨m,hm,rows,hrows,?_,?_⟩
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [m]
    · intro v _ hv
      simp [m,hv]
  · have hn (v : Fin K) (hv : 0 < v.val) : m v = 0 := by
      have he : v ≠ 0 := by
        intro he
        simp [he] at hv
      simp [m,he]
    rw [binaryCommonTailCoefficient_one_color hK htail ht hm hrows hn]
    simp only [rows,ite_eq_left rfl,hpad,ite_true]

end Foulkes.FixedScale
