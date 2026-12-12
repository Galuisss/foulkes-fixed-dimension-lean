import Foulkes.FixedScale.BinaryHeadSlope
import Foulkes.FixedScale.BinaryRealInversion

open scoped BigOperators

namespace Foulkes.FixedScale

namespace Configuration

noncomputable def binaryU {r : ℕ} (x : Configuration r) : ℝ := binarySchurFrequency x.rows

theorem binaryU_half_le {r : ℕ} (x : Configuration r) : 1/2 ≤ x.binaryU := by
  unfold binaryU binarySchurFrequency
  have he : x.rows binarySecond ≤ x.rows 0 := x.sorted (Fin.zero_le _)
  have he' : (x.rows binarySecond : ℝ) ≤ x.rows 0 := by exact_mod_cast he
  linarith only [he']

theorem binaryU_eq_degree {r : ℕ} (x : Configuration r) :
    x.binaryU = ((x.a : ℝ)*x.b-2*x.m-x.tail+1)/2 := by
  have h := x.size
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
  change x.rows 0+(x.rows binarySecond+x.tail) = x.a*x.b at h
  rw [← add_assoc] at h
  have h' : (x.rows 0 : ℝ)+x.m+(x.tail : ℝ) = (x.a : ℝ)*x.b := by exact_mod_cast h
  unfold binaryU binarySchurFrequency
  have he : (x.rows binarySecond : ℝ) = x.m := rfl
  linarith only [he,h']

theorem binary_frequency_shift_le {r : ℕ} (x : Configuration r) (i j : ℕ) :
    |binaryShiftedFrequency x.binaryU i j-x.binaryU| ≤ (i+j : ℕ)/2 := by
  unfold binaryShiftedFrequency
  rw [show x.binaryU+((i : ℝ)-j)/2-x.binaryU = ((i : ℝ)-j)/2 by ring,
    abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg i (α := ℝ)],by linarith only [Nat.cast_nonneg j (α := ℝ)]⟩

end Configuration

/-- The zero-color block retains a fixed fraction of each dimension
and the whole saddle scale remains within the two dimensions. -/
theorem binaryZeroColor_slots {K d n i j : ℕ} {M : ℝ} (hMn : M ≤ n)
    (hKM : (K : ℝ) ≤ M/2) (hdn : d ≤ 2*n) {m : Fin K → ℕ}
    (h : m ∈ binarySmallCountSet K i j) :
    M/2 ≤ (n-∑ v, m v : ℕ) ∧ (1/6 : ℝ)*(d+(n-∑ v, m v) : ℕ) ≤ (n-∑ v, m v : ℕ) := by
  have hl : (∑ v, m v) ≤ K := (binaryWeightedCounts_ge_total m).trans (by
    have hw := (Finset.mem_filter.mp h).2
    omega)
  have hnK : (K : ℝ) ≤ n := by linarith only [hKM,hMn,Nat.cast_nonneg K (α := ℝ)]
  have hln : (∑ v, m v) ≤ n := hl.trans (by exact_mod_cast hnK)
  have hl' : ((∑ v, m v : ℕ) : ℝ) ≤ K := by exact_mod_cast hl
  have hd' : (d : ℝ) ≤ 2*n := by exact_mod_cast hdn
  rw [Nat.cast_add,Nat.cast_sub hln]
  refine ⟨by linarith only [hl',hKM,hMn],?_⟩
  linarith only [hl',hKM,hMn,hd']

/-- The reference deficit at the desired frequency has the genuine
second-row scale for every admissible pair of count and shape groups. -/
theorem binaryHeadDeficit_scale {r : ℕ} (x : Configuration r) {M : ℝ} (hM : 4 ≤ M) (hm : M^2=x.m)
    (hKM : (x.tail : ℝ) ≤ M/4) (ha : 2*x.tail ≤ x.a) {i j : ℕ}
    {m : Fin x.tail → ℕ} (hg : m ∈ binarySmallCountSet x.tail i j) {rows : BinarySmallShapes x.tail}
    (hr : rows ∈ binarySmallShapeSet m) :
    M^2/2 ≤ binaryCommonHeadTop x.a x.b m rows-x.binaryU ∧
      binaryCommonHeadTop x.a x.b m rows-x.binaryU ≤ 2*M^2 := by
  have hTop := abs_le.mp (binaryCommonHeadTop_close ha (show x.tail ≤ x.b by have := x.a_le_b; omega) hg hr)
  have hK : (0 : ℝ) ≤ x.tail := by positivity
  have hKsq := (sq_le_sq₀ hK (show 0 ≤ M/4 by linarith)).2 hKM
  rw [x.binaryU_eq_degree,← hm]
  constructor <;> nlinarith only [hTop.1,hTop.2,hK,hKsq,hM,mul_nonneg
    (show 0 ≤ M-4 by linarith only [hM]) (show 0 ≤ M by linarith only [hM]),hKM]

/-- The positive saddle is uniquely attained below the explicit
upper tilt (4/M). -/
theorem binaryPositiveSaddle_exists {r : ℕ} (x : Configuration r) {M : ℝ} (hM : 4 ≤ M) (hm : M^2=x.m)
    (hKM : (x.tail : ℝ) ≤ M/4) (hMa : M ≤ x.a) (ha : 4*x.tail ≤ x.a) {i j : ℕ}
    {m : Fin x.tail → ℕ} (hg : m ∈ binarySmallCountSet x.tail i j) {rows : BinarySmallShapes x.tail}
    (hr : rows ∈ binarySmallShapeSet m) :
    ∃! β : ℝ, 0 < β ∧ β < 4/M ∧ binaryCommonHeadSlope x.a x.b m rows β = x.binaryU := by
  have hb : M ≤ x.b := hMa.trans (by exact_mod_cast x.a_le_b)
  have hn := ha.trans x.a_le_b
  have hq := (binaryZeroColor_slots (d := x.a) hb
    (show (x.tail : ℝ) ≤ M/2 by linarith only [hKM,hM])
    (by have := x.a_le_b; omega) hg).1
  have hqp : 0 < x.b-∑ v, m v := by
    exact_mod_cast (show (0 : ℝ) < (x.b-∑ v, m v : ℕ) by linarith only [hq,hM])
  have hE := (binaryHeadDeficit_scale x hM hm hKM (by omega) hg hr).1
  have hMp : 0 < M := by linarith only [hM]
  have hHi : 2/(4/M)^2+(x.tail : ℝ)/(4/M) < binaryCommonHeadTop x.a x.b m rows-x.binaryU := by
    refine lt_of_lt_of_le ?_ hE
    have he : 2/(4/M)^2+(x.tail : ℝ)/(4/M) = M^2/8+(x.tail : ℝ)*M/4 := by
      field_simp [hMp.ne']
      ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hKM hMp.le,sq_pos_of_pos hMp]
  exact binaryCommonHeadSaddle_exists_unique (by omega) (by omega) (by have := x.a_ge_two; omega)
    hg hqp hr (by have := x.binaryU_half_le; linarith) (by positivity) hHi

/-- A zero tilt lies in the compact dimension regime. -/
theorem binaryZeroSaddle_compact {r : ℕ} (x : Configuration r) {M : ℝ} (hM : 4 ≤ M) (hm : M^2=x.m)
    (hKM : (x.tail : ℝ) ≤ M/4) (hb : x.b ≤ 2*x.a) (hu : x.binaryU ≤ M*Real.sqrt M) :
    ((x.a+x.b : ℕ) : ℝ) ≤ 6*M := by
  have hMp : 0 < M := by linarith only [hM]
  have hs : Real.sqrt M ≤ M/2 := by
    apply (Real.sqrt_le_left (show 0 ≤ M/2 by positivity)).2
    nlinarith only [mul_nonneg (show 0 ≤ M-4 by linarith only [hM]) hMp.le]
  have he := x.binaryU_eq_degree
  rw [← hm] at he
  have hba : (x.a : ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
  have hb' : (x.b : ℝ) ≤ 2*x.a := by exact_mod_cast hb
  have hma : (x.a : ℝ) ≤ 2*M := by
    by_contra! hn
    have hp := mul_lt_mul_of_pos_right hn (show 0 < 2*M by positivity)
    have hq := mul_lt_mul_of_pos_left hn x.a_pos
    nlinarith only [he,hu,hKM,hM,hp,hq,mul_le_mul_of_nonneg_left hs hMp.le,
      mul_le_mul_of_nonneg_left hba x.a_pos.le,
      mul_nonneg (show 0 ≤ M-4 by linarith only [hM]) hMp.le]
  push_cast
  linarith only [hma,hb']

end Foulkes.FixedScale
