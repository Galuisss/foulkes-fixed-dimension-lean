import Foulkes.FixedScale.BinarySaddleSelection

open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def binaryWideTilt : ℝ := Real.exp (-1)/32

noncomputable def binaryCompactDiameter : ℝ := 12/binaryWideTilt

theorem binaryWideTilt_pos : 0 < binaryWideTilt := by unfold binaryWideTilt; positivity

theorem binaryWideTilt_le_one : binaryWideTilt ≤ 1 := by
  unfold binaryWideTilt
  have h := Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)
  linarith only [h]

theorem binaryCompactDiameter_lower : 6 ≤ binaryCompactDiameter := by
  unfold binaryCompactDiameter
  apply (le_div_iff₀ binaryWideTilt_pos).mpr
  linarith only [binaryWideTilt_le_one]

/-- Where the binary dimensions exceed a fixed multiple of the
saddle scale, the positive saddle has a uniform inverse-scale tilt. -/
theorem binaryPositiveSaddle_wide_lower {r : ℕ} (x : Configuration r) {M : ℝ}
    (hM : 4 ≤ M) (hm : M^2=x.m) (hKM : (x.tail : ℝ) ≤ M/4)
    (hMa : M ≤ x.a) (ha : 4*x.tail ≤ x.a) (hb : x.b ≤ 2*x.a)
    (hwide : binaryCompactDiameter*M < (x.a+x.b : ℕ)) {i j : ℕ}
    {m : Fin x.tail → ℕ} (hg : m ∈ binarySmallCountSet x.tail i j) {rows : BinarySmallShapes x.tail}
    (hr : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 < β) (hs : binaryCommonHeadSlope x.a x.b m rows β = x.binaryU) :
    binaryWideTilt < β*M := by
  let t := binaryWideTilt/M
  let L := ⌊M/2⌋₊
  have hMp : 0 < M := by linarith only [hM]
  have ht : 0 < t := div_pos binaryWideTilt_pos hMp
  have hb' : (x.b : ℝ) ≤ 2*x.a := by exact_mod_cast hb
  have hcut : 4 ≤ t*(x.a : ℝ) := by
    rw [Nat.cast_add] at hwide
    have h := mul_lt_mul_of_pos_left (show binaryCompactDiameter*M < 3*(x.a : ℝ) by linarith only [hb',hwide]) ht
    have he : t*(binaryCompactDiameter*M) = 12 := by
      unfold t binaryCompactDiameter
      field_simp [binaryWideTilt_pos.ne',hMp.ne']
    rw [he] at h
    nlinarith only [h]
  have hbM : M ≤ x.b := hMa.trans (by exact_mod_cast x.a_le_b)
  have hq := (binaryZeroColor_slots (d := x.a) hbM
    (show (x.tail : ℝ) ≤ M/2 by linarith only [hKM,hM]) (by have := x.a_le_b; omega) hg).1
  have hqp : 0 < x.b-∑ v, m v := by
    exact_mod_cast (show (0 : ℝ) < (x.b-∑ v, m v : ℕ) by linarith only [hq,hM])
  have hL : (L : ℝ) ≤ M/2 := Nat.floor_le (by positivity)
  have hL' : M/4 ≤ (L : ℝ) := by
    have h := Nat.lt_floor_add_one (M/2)
    linarith only [h,hM]
  have hLq : L ≤ x.b-∑ v, m v := by exact_mod_cast hL.trans hq
  have hLt : t*(L : ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hL ht.le).trans ?_
    have he : t*(M/2) = binaryWideTilt/2 := by
      unfold t
      field_simp [hMp.ne']
    rw [he]
    linarith only [binaryWideTilt_le_one]
  have hDf := (binaryHeadDeficit_scale x hM hm hKM (by omega) hg hr).2
  have hgap : binaryCommonHeadTop x.a x.b m rows-x.binaryU < (L : ℝ)*Real.exp (-1)/(2*t) := by
    have hbase : (M/4)*Real.exp (-1)/(2*t) = 4*M^2 := by
      unfold t binaryWideTilt
      field_simp [(Real.exp_pos (-1)).ne',hMp.ne']
      ring
    have h4 : 4*M^2 ≤ (L : ℝ)*Real.exp (-1)/(2*t) :=
      hbase ▸ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL' (Real.exp_pos _).le) (by positivity)
    nlinarith only [hDf,h4,sq_pos_of_pos hMp]
  have h := binaryCommonHeadSaddle_lower_cutoff (by omega : 3*x.tail ≤ x.a)
    (by have := x.a_le_b; omega : x.tail ≤ x.b) (by have := x.a_ge_two; omega)
    hg hqp hr hβ ht hs hLq hLt hcut hgap
  exact (div_lt_iff₀ hMp).1 h

/-- Uniform calibration chooses zero or the unique positive saddle.
The positive branch has the lower tilt needed by the odd Weyl factor,
and the same compact-or-wide alternative works in both branches. -/
theorem binarySaddle_exists_calibrated :
    ∃ c : ℝ, 0 < c ∧ ∀ {r : ℕ} (x : Configuration r) {M : ℝ}, 4 ≤ M → M^2=x.m →
      (x.tail : ℝ) ≤ M/4 → M ≤ x.a → 4*x.tail ≤ x.a → x.b ≤ 2*x.a →
      ∀ {i j : ℕ} {m : Fin x.tail → ℕ}, m ∈ binarySmallCountSet x.tail i j →
      ∀ {rows : BinarySmallShapes x.tail}, rows ∈ binarySmallShapeSet m →
      ∃ β, 0 ≤ β ∧ β*M ≤ 4 ∧
        (((x.a+x.b : ℕ) : ℝ) ≤ binaryCompactDiameter*M ∨ binaryWideTilt ≤ β*M) ∧
        ((β = 0 ∧ x.binaryU ≤ M*Real.sqrt M) ∨
          (0 < β ∧ c/(M*Real.sqrt M) ≤ β ∧
            binaryCommonHeadSlope x.a x.b m rows β = x.binaryU)) := by
  obtain ⟨C,hC,hSlope⟩ := binaryCommonHeadSlope_upper_compact
  let A := binaryCompactDiameter
  have hA : 0 < A := by unfold A; linarith only [binaryCompactDiameter_lower]
  let c := min binaryWideTilt (1/(C*A*(A+1)^2))
  have hc₀ : 0 < C*A*(A+1)^2 := by positivity
  have hc : 0 < c := lt_min binaryWideTilt_pos (by positivity)
  refine ⟨c,hc,?_⟩
  intro r x M hM hm hKM hMa ha hb i j m hg rows hr
  have hMp : 0 < M := by linarith only [hM]
  have hsqrt : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMp
  have hsqrt₁ : 1 ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hMp.le]
    norm_num
    linarith only [hM]
  by_cases hu : x.binaryU ≤ M*Real.sqrt M
  · have hS := binaryZeroSaddle_compact x hM hm hKM hb hu
    have hAc : 6*M ≤ A*M := mul_le_mul_of_nonneg_right binaryCompactDiameter_lower hMp.le
    exact ⟨0,le_rfl,by norm_num,Or.inl (hS.trans hAc),Or.inl ⟨rfl,hu⟩⟩
  · obtain ⟨β,⟨hβ,hup,hμ⟩,_⟩ := binaryPositiveSaddle_exists x hM hm hKM hMa ha hg hr
    have hup' : β*M ≤ 4 := ((lt_div_iff₀ hMp).1 hup).le
    refine ⟨β,hβ.le,hup',?_,Or.inr ⟨hβ,?_,hμ⟩⟩
    · by_cases h : ((x.a+x.b : ℕ) : ℝ) ≤ A*M
      · exact Or.inl h
      · exact Or.inr (binaryPositiveSaddle_wide_lower x hM hm hKM hMa ha hb (lt_of_not_ge h) hg hr hβ hμ).le
    · by_cases h : ((x.a+x.b : ℕ) : ℝ) ≤ A*M
      · have hR : 0 < (A+1)*M := by positivity
        have hsize : ((x.a+x.b+x.tail : ℕ) : ℝ) ≤ (A+1)*M := by
          rw [Nat.cast_add]
          nlinarith only [h,hKM,hM]
        have hMb : (x.b : ℝ) ≤ A*M := by
          rw [Nat.cast_add] at h
          linarith only [h,x.a_pos]
        have hslope := hSlope (d := x.a) (n := x.b) (by omega) (by have := x.a_le_b; omega)
          hg hr hβ.le hR hsize
        rw [hμ] at hslope
        have hμ' : x.binaryU ≤ (C*A*(A+1)^2)*(M^3*β) := by
          refine hslope.trans ?_
          calc
            _ ≤ C*(A*M)*((A+1)*M)^2*β := by gcongr
            _ = _ := by ring
        have hcalc : 1/(C*A*(A+1)^2) ≤ β*(M*Real.sqrt M) := by
          apply (div_le_iff₀ hc₀).2
          have hh := lt_of_not_ge hu
          have hdiv := div_le_div_of_nonneg_right (hh.le.trans hμ') (show 0 ≤ M*Real.sqrt M by positivity)
          rw [div_self (mul_pos hMp hsqrt).ne'] at hdiv
          convert hdiv using 1
          have hsq := Real.sq_sqrt hMp.le
          field_simp [hMp.ne',hsqrt.ne']
          rw [hsq]
        exact (div_le_iff₀ (mul_pos hMp hsqrt)).2 ((min_le_right _ _).trans hcalc)
      · have hlow := binaryPositiveSaddle_wide_lower x hM hm hKM hMa ha hb (lt_of_not_ge h) hg hr hβ hμ
        apply (div_le_iff₀ (mul_pos hMp hsqrt)).2
        exact (min_le_left _ _).trans (hlow.le.trans
          (by simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left hsqrt₁ (show 0 ≤ β*M by positivity)))

end Foulkes.FixedScale
