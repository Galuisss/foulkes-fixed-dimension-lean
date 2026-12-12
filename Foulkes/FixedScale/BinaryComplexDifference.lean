import Foulkes.FixedScale.BinaryPairedHookProduct

open Foulkes.Finite Filter Topology
open scoped BigOperators

namespace Foulkes.FixedScale

private def binaryFactorial {R : Type*} [CommMonoid R] (f : ℕ → R) (d : ℕ) : R :=
  ∏ j ∈ Finset.range d, f (j+1)

private def binaryFieldGaussian {R : Type*} [Field R] (f : ℕ → R) (d n : ℕ) : R :=
  ∏ j ∈ Finset.range n, f (d+j+1)/f (j+1)

private theorem binaryFactorial_ne_zero {R : Type*} [Field R] {f : ℕ → R}
    (hf : ∀ t, 0 < t → f t ≠ 0) (d : ℕ) : binaryFactorial f d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ hf _ (Nat.succ_pos j)

private theorem binaryFieldGaussian_factorial {R : Type*} [Field R] {f : ℕ → R}
    (hf : ∀ t, 0 < t → f t ≠ 0) (d n : ℕ) :
    binaryFieldGaussian f d n = binaryFactorial f (d+n)/(binaryFactorial f d*binaryFactorial f n) := by
  have he : binaryFactorial f (d+n) =
      binaryFactorial f d*(∏ j ∈ Finset.range n, f (d+j+1)) := by
    unfold binaryFactorial
    rw [Finset.prod_range_add]
  rw [binaryFieldGaussian,Finset.prod_div_distrib,he]
  change (_ : R) / binaryFactorial f n = _
  field_simp [binaryFactorial_ne_zero hf]

private theorem binaryFactorial_split {R : Type*} [CommMonoid R] (f : ℕ → R)
    {d l : ℕ} (hl : l ≤ d) :
    binaryFactorial f d = binaryFactorial f (d-l)*(∏ j ∈ Finset.range l, f (d-j)) := by
  conv_lhs => rw [← Nat.sub_add_cancel hl]
  unfold binaryFactorial
  rw [Finset.prod_range_add, ← Finset.prod_range_reflect (fun j ↦ f (d-j)) l]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  congr 1
  omega

private theorem binaryFieldGaussian_swap {R : Type*} [Field R] {f : ℕ → R}
    (hf : ∀ t, 0 < t → f t ≠ 0) {a b l : ℕ} (ha : l ≤ a) (hab : a ≤ b) :
    binaryFieldGaussian f a (b-l) = binaryFieldGaussian f b (a-l)*
      ∏ j ∈ Finset.range l, f (b-j)/f (a-j) := by
  have hb := ha.trans hab
  have he : a+(b-l)=b+(a-l) := by omega
  have hA : (∏ j ∈ Finset.range l, f (a-j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf _ (Nat.sub_pos_of_lt ((Finset.mem_range.mp hj).trans_le ha))
  have hB : (∏ j ∈ Finset.range l, f (b-j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf _ (Nat.sub_pos_of_lt ((Finset.mem_range.mp hj).trans_le hb))
  rw [binaryFieldGaussian_factorial hf,binaryFieldGaussian_factorial hf,he,
    binaryFactorial_split f ha,binaryFactorial_split f hb,Finset.prod_div_distrib]
  field_simp [binaryFactorial_ne_zero hf]

private theorem binaryComplexQuantum_ne_zero_of_re {z : ℂ} (hz : 0 < z.re) {t : ℕ} (ht : 0 < t) :
    binaryComplexQuantum z t ≠ 0 := by
  have ht₀ : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hw : 0 < ((t : ℂ)*z/2).re := by
    simp only [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
      Complex.div_ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact div_pos (mul_pos (by exact_mod_cast ht) hz) (by norm_num)
  have hw₀ : ((t : ℂ)*z/2) ≠ 0 := fun h ↦ by simp [h] at hw
  rw [binaryComplexQuantum,normalizedSinh,ite_eq_right hw₀]
  apply mul_ne_zero ht₀ (div_ne_zero _ hw₀)
  intro hs
  rw [Complex.sinh,div_eq_zero_iff] at hs
  have hE := sub_eq_zero.mp (hs.resolve_right (by norm_num))
  have hh := congrArg norm hE
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at hh
  have hEq := Real.exp_injective hh
  linarith only [hw,hEq]

private theorem binaryComplexGaussianFactor_field {z : ℂ} (hz : 0 < z.re) (d n : ℕ) :
    binaryComplexGaussianFactor d n z = binaryFieldGaussian (binaryComplexQuantum z) d n := by
  rw [binaryComplexGaussianFactor_eq_normalizedSinhProduct hz]
  unfold binaryNormalizedSinhProduct binaryFieldGaussian binaryComplexQuantum
  push_cast
  rfl

noncomputable def binaryCommonLocalLogRatio {K : ℕ} (a b : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (z : ℂ) : ℂ :=
  (∑ j ∈ Finset.range (∑ v, m v), binaryLocalShiftLog z a b (-(j : ℝ))) -
    ∑ s : BinaryCommonCells rows, binaryLocalShiftLog z a b (-binaryCommonCellShift s)

private theorem exp_binaryLocalShiftLog_nat {z : ℂ} (hz : 0 < z.re) {a b : ℕ}
    {t : ℝ} {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (ha : (A : ℝ) = a+t) (hb : (B : ℝ) = b+t) :
    Complex.exp (binaryLocalShiftLog z a b t) = binaryComplexQuantum z B / binaryComplexQuantum z A := by
  have hQ (n : ℕ) (hn : 0 < n) : normalizedSinh ((n : ℂ)*z/2) ≠ 0 := by
    have h := binaryComplexQuantum_ne_zero_of_re hz hn
    unfold binaryComplexQuantum at h
    exact fun he ↦ h (by rw [he,mul_zero])
  unfold binaryLocalShiftLog
  rw [← ha, ← hb, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.exp_sub,
    exp_binaryLocalQuantumLog (by exact_mod_cast hB.ne') (hQ _ hB),
    exp_binaryLocalQuantumLog (by exact_mod_cast hA.ne') (hQ _ hA)]
  rfl

private theorem binaryCommonContent_cast {K d : ℕ} (hd : 2*K ≤ d)
    {rows : BinarySmallShapes K} (s : BinaryCommonCells rows) :
    ((d-(s.1.val+1)-s.2.1.val+s.2.2.val+1 : ℕ) : ℝ) = (d : ℝ)-binaryCommonCellShift s := by
  have hv := s.1.isLt
  have hi := s.2.1.isLt
  have h₁ : s.1.val+1 ≤ d := by omega
  have h₂ : s.2.1.val ≤ d-(s.1.val+1) := by omega
  simp only [binaryCommonCellShift,Nat.cast_add,Nat.cast_one,Nat.cast_sub h₁,Nat.cast_sub h₂]
  ring

/-- The common contour products cancel to the exponential of the
matched shift-log expression on the positive-tilt half-plane. -/
theorem binaryCommonComplexHookProduct_eq_mul_exp_ratio {K a b : ℕ} (ha : 2*K ≤ a) (hab : a ≤ b)
    (m : Fin K → ℕ) (rows : BinarySmallShapes K) (hl : (∑ v, m v) ≤ a)
    {z : ℂ} (hz : 0 < z.re) :
    binaryCommonComplexHookProduct a b m rows z = binaryCommonComplexHookProduct b a m rows z *
      Complex.exp (binaryCommonLocalLogRatio a b m rows z) := by
  let f := binaryComplexQuantum z
  have hf (t : ℕ) (ht : 0 < t) : f t ≠ 0 := binaryComplexQuantum_ne_zero_of_re hz ht
  let l := ∑ v, m v
  have hslot (j : ℕ) (hj : j ∈ Finset.range l) :
      Complex.exp (binaryLocalShiftLog z a b (-(j : ℝ))) = f (b-j)/f (a-j) := by
    have ja : j < a := (Finset.mem_range.mp hj).trans_le hl
    have jb := ja.trans_le hab
    exact exp_binaryLocalShiftLog_nat hz (Nat.sub_pos_of_lt ja) (Nat.sub_pos_of_lt jb)
      (by rw [Nat.cast_sub ja.le]; ring) (by rw [Nat.cast_sub jb.le]; ring)
  let A (s : BinaryCommonCells rows) := a-(s.1.val+1)-s.2.1.val+s.2.2.val+1
  let B (s : BinaryCommonCells rows) := b-(s.1.val+1)-s.2.1.val+s.2.2.val+1
  let H (s : BinaryCommonCells rows) := binaryHookLength (rows s.1) s.2.1 s.2.2.val
  have hcell (s : BinaryCommonCells rows) :
      Complex.exp (binaryLocalShiftLog z a b (-binaryCommonCellShift s)) = f (B s)/f (A s) :=
    exp_binaryLocalShiftLog_nat hz (Nat.succ_pos _) (Nat.succ_pos _)
      ((binaryCommonContent_cast ha s).trans (by ring))
      ((binaryCommonContent_cast (ha.trans hab) s).trans (by ring))
  have hprod :
      (∏ s, f (A s)/f (H s)) =
        (∏ s, f (B s)/f (H s))/(∏ s, f (B s)/f (A s)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    field_simp [hf _ (by exact Nat.succ_pos _ : 0 < A s),hf _ (by exact Nat.succ_pos _ : 0 < B s),
      hf _ (binaryHookLength_pos s.2.2.isLt)]
  unfold binaryCommonComplexHookProduct binaryCommonLocalLogRatio
  rw [binaryComplexGaussianFactor_field hz,binaryComplexGaussianFactor_field hz,
    binaryFieldGaussian_swap hf hl hab,Complex.exp_sub,Complex.exp_sum,Complex.exp_sum]
  change (binaryFieldGaussian f b (a-l)*(∏ j ∈ Finset.range l, f (b-j)/f (a-j)))*
      (∏ s, f (A s)/f (H s)) =
    (binaryFieldGaussian f b (a-l)*(∏ s, f (B s)/f (H s)))*
      ((∏ j ∈ Finset.range l, Complex.exp (binaryLocalShiftLog z a b (-(j : ℝ))))/
        (∏ s, Complex.exp (binaryLocalShiftLog z a b (-binaryCommonCellShift s))))
  rw [Finset.prod_congr rfl hslot]
  simp_rw [hcell]
  rw [hprod]
  ring

end Foulkes.FixedScale
