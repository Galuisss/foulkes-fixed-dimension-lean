import Foulkes.FixedScale.Legendre
import Foulkes.Finite.Weights

open MeasureTheory Set Filter Topology
open Foulkes.Finite

namespace Foulkes.FixedScale

/-- In pure-color log coordinates zᵢ = log t + d log xᵢ, every inner
monomial has as its log parameter a weighted average of the zᵢ. -/
noncomputable def colorLogParameter {r d : ℕ} (α : InnerWeights r d) (z : Fin r → ℝ) : ℝ :=
  (∑ i, (α.val i : ℝ) * z i) / d

def pureColor {r : ℕ} (d : ℕ) (i : Fin r) : InnerWeights r d :=
  ⟨fun j ↦ if j = i then d else 0, by
    classical
    simp [Finset.mem_piAntidiag]⟩

theorem colorLogParameter_pure {r d : ℕ} (hd : 0 < d) (z : Fin r → ℝ) (i : Fin r) :
    colorLogParameter (pureColor d i) z = z i := by
  classical
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [colorLogParameter, pureColor, apply_ite (Nat.cast : ℕ → ℝ), hd₀, mul_comm]

theorem colorLogParameter_neg {r d : ℕ} (hd : 0 < d) {z : Fin r → ℝ}
    (hz : ∀ i, z i < 0) (α : InnerWeights r d) : colorLogParameter α z < 0 := by
  have hsum := (Finset.mem_piAntidiag.mp α.property).1
  have hex : ∃ i, 0 < α.val i := by
    by_contra! he
    have heq (i : Fin r) : α.val i = 0 := Nat.le_antisymm (he i) (Nat.zero_le _)
    simp [heq] at hsum
    omega
  obtain ⟨i, hi⟩ := hex
  have h₀ : (0 : ℝ) < α.val i := by exact_mod_cast hi
  have hsum' : 0 < ∑ j, -((α.val j : ℝ) * z j) :=
    Finset.sum_pos' (fun j _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hz j).le))
      ⟨i, Finset.mem_univ _, neg_pos.mpr (mul_neg_of_pos_of_neg h₀ (hz i))⟩
  rw [Finset.sum_neg_distrib, neg_pos] at hsum'
  exact div_neg_of_neg_of_pos hsum' (by exact_mod_cast hd)

theorem colorLogParameter_affine {r d : ℕ} (α : InnerWeights r d) (u : ℝ) (v : Fin r → ℝ) :
    colorLogParameter α (fun i ↦ u + (d : ℝ) * v i) = u + ∑ i, (α.val i : ℝ) * v i ∨ d = 0 := by
  by_cases hd : d = 0
  · exact Or.inr hd
  left
  have hsum : (∑ i, (α.val i : ℝ)) = d := by exact_mod_cast (Finset.mem_piAntidiag.mp α.property).1
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold colorLogParameter
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
  have h : (∑ i, (α.val i : ℝ) * ((d : ℝ) * v i)) = (d : ℝ) * ∑ i, (α.val i : ℝ) * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h]
  field_simp

noncomputable def pureEulerPressure (r d : ℕ) (z : Fin r → ℝ) : ℝ :=
  ∑ α : InnerWeights r d, binaryPotential (colorLogParameter α z)

noncomputable def pureEulerObjective {r : ℕ} (d : ℕ) (load z : Fin r → ℝ) : ℝ :=
  pureEulerPressure r d z + ∑ i, load i * (-z i)

private theorem load_le_pureEulerObjective {r d : ℕ} (hd : 0 < d)
    {load z : Fin r → ℝ} (hload : ∀ i, 0 ≤ load i) (hz : ∀ i, z i < 0) (i : Fin r) :
    load i * (-z i) ≤ pureEulerObjective d load z := by
  have hpressure : 0 ≤ pureEulerPressure r d z :=
    Finset.sum_nonneg fun α _ ↦ binaryPotential_nonneg (colorLogParameter_neg hd hz α)
  exact (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hload j) (neg_nonneg.mpr (hz j).le)) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left hpressure)

private theorem barrier_le_pureEulerObjective {r d : ℕ} (hd : 0 < d)
    {load z : Fin r → ℝ} (hload : ∀ i, 0 ≤ load i) (hz : ∀ i, z i < 0) (i : Fin r) :
    binaryPotential (z i) ≤ pureEulerObjective d load z := by
  rw [← colorLogParameter_pure hd z i]
  exact (Finset.single_le_sum
    (fun α _ ↦ binaryPotential_nonneg (colorLogParameter_neg hd hz α))
    (Finset.mem_univ (pureColor d i))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hload j) (neg_nonneg.mpr (hz j).le)))

private theorem barrier_upper_implies_log_upper {v C : ℝ} (hv : v < 0) (hC : 0 < C)
    (h : binaryPotential v ≤ C) : v ≤ Real.log (1 - Real.exp (-C)) := by
  have h₀ : 0 < 1 - Real.exp v := sub_pos.mpr (Real.exp_lt_one_iff.mpr hv)
  have h₁ : 0 < 1 - Real.exp (-C) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hC))
  have he : Real.exp (-C) ≤ 1 - Real.exp v := by
    rw [← Real.exp_log h₀, Real.exp_le_exp]
    unfold binaryPotential at h
    linarith
  apply Real.exp_le_exp.1
  rw [Real.exp_log h₁]
  linarith

private theorem pureEulerObjective_continuousOn {r d : ℕ} (hd : 0 < d) (load : Fin r → ℝ) :
    ContinuousOn (pureEulerObjective d load) {z | ∀ i, z i < 0} := by
  apply continuousOn_of_forall_continuousAt
  intro z hz
  have hp (α : InnerWeights r d) : ContinuousAt (colorLogParameter α) z := by
    unfold colorLogParameter
    exact ((continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).div_const _).continuousAt
  have hf (α : InnerWeights r d) : ContinuousAt (fun z ↦ binaryPotential (colorLogParameter α z)) z :=
    (hasDerivAt_binaryPotential (colorLogParameter_neg hd hz α)).continuousAt.comp (f := colorLogParameter α) (hp α)
  unfold pureEulerObjective pureEulerPressure
  exact (tendsto_finsetSum _ fun α _ ↦ (hf α).tendsto).add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i).neg).continuousAt

/-- The real finite Euler objective has an interior minimum for every
strictly positive load. Pure-color factors control the finite boundary
and the load controls arbitrarily negative log coordinates. -/
theorem exists_pureEuler_min {r d : ℕ} (hd : 0 < d) {load : Fin r → ℝ}
    (hload : ∀ i, 0 < load i) :
    ∃ z : Fin r → ℝ, (∀ i, z i < 0) ∧ ∀ w : Fin r → ℝ,
      (∀ i, w i < 0) → pureEulerObjective d load z ≤ pureEulerObjective d load w := by
  let z₀ : Fin r → ℝ := fun _ ↦ -1
  have hz₀ : ∀ i, z₀ i < 0 := fun _ ↦ by norm_num [z₀]
  let C := pureEulerObjective d load z₀ + 1
  have h₀ : 0 ≤ pureEulerObjective d load z₀ := by
    exact add_nonneg
      (Finset.sum_nonneg fun α _ ↦ binaryPotential_nonneg (colorLogParameter_neg hd hz₀ α))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hload i).le (neg_nonneg.mpr (hz₀ i).le))
  have hC : 0 < C := by dsimp [C]; linarith
  let lo (i : Fin r) : ℝ := -C / load i
  let hi : ℝ := Real.log (1 - Real.exp (-C))
  let K : Set (Fin r → ℝ) := Set.Icc lo (fun _ ↦ hi)
  have hhi : hi < 0 := by
    change Real.log (1 - Real.exp (-C)) < 0
    exact Real.log_neg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hC)))
      (by linarith [Real.exp_pos (-C)])
  have hK {z : Fin r → ℝ} (hz : ∀ i, z i < 0) (hcz : pureEulerObjective d load z ≤ C) :
      z ∈ K := by
    constructor
    · intro i
      have hle := (load_le_pureEulerObjective hd (fun j ↦ (hload j).le) hz i).trans hcz
      change -C / load i ≤ z i
      exact (div_le_iff₀ (hload i)).2 (by linarith only [hle])
    · intro i
      exact barrier_upper_implies_log_upper (hz i) hC
        ((barrier_le_pureEulerObjective hd (fun j ↦ (hload j).le) hz i).trans hcz)
  have hin {z : Fin r → ℝ} (hz : z ∈ K) : ∀ i, z i < 0 :=
    fun i ↦ (hz.2 i).trans_lt hhi
  have hz₀K : z₀ ∈ K := hK hz₀ (by dsimp [C]; linarith)
  obtain ⟨z, hzK, hz⟩ := (show IsCompact K from isCompact_Icc).exists_isMinOn
    ⟨z₀, hz₀K⟩ ((pureEulerObjective_continuousOn hd load).mono fun _ hz ↦ hin hz)
  refine ⟨z, hin hzK, fun w hw ↦ ?_⟩
  by_cases hcw : pureEulerObjective d load w ≤ C
  · exact hz (hK hw hcw)
  · exact (hz hz₀K).trans (le_trans (by dsimp [C]; linarith) (le_of_not_ge hcw))


private theorem binaryPotential_support_strict {z w : ℝ} (hz : z < 0) (hw : w < 0) (hne : w ≠ z) :
    binaryPotential z + binaryDensity z * (w - z) < binaryPotential w := by
  have hz' : 0 < 1 - Real.exp z := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz)
  have hw' : 0 < 1 - Real.exp w := sub_pos.mpr (Real.exp_lt_one_iff.mpr hw)
  have he : Real.exp z * (w - z) < Real.exp w - Real.exp z := by
    have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (sub_ne_zero.mpr hne)) (Real.exp_pos z)
    rw [← Real.exp_add, sub_add_cancel] at h
    linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hw' hz')
  rw [Real.log_div hw'.ne' hz'.ne'] at hl
  have heq : (1 - Real.exp w) / (1 - Real.exp z) - 1 =
      -((Real.exp w - Real.exp z) / (1 - Real.exp z)) := by field_simp; ring
  rw [heq] at hl
  unfold binaryPotential binaryDensity
  rw [div_mul_eq_mul_div]
  linarith only [hl, div_lt_div_of_pos_right he hz']

private theorem binaryPotential_midpoint_le {z w : ℝ} (hz : z < 0) (hw : w < 0) :
    binaryPotential ((z+w)/2) ≤ (binaryPotential z + binaryPotential w) / 2 := by
  have hmid : (z+w)/2 < 0 := by linarith
  linarith only [binaryPotential_support hmid hz, binaryPotential_support hmid hw]

private theorem binaryPotential_midpoint_lt {z w : ℝ} (hz : z < 0) (hw : w < 0) (hne : z ≠ w) :
    binaryPotential ((z+w)/2) < (binaryPotential z + binaryPotential w) / 2 := by
  have hmid : (z+w)/2 < 0 := by linarith
  have hne' : z ≠ (z+w)/2 := by
    intro h
    apply hne
    linarith
  linarith only [binaryPotential_support_strict hmid hz hne', binaryPotential_support hmid hw]

theorem pureEulerObjective_midpoint_lt {r d : ℕ} (hd : 0 < d) {load z w : Fin r → ℝ}
    (hz : ∀ i, z i < 0) (hw : ∀ i, w i < 0) (hne : z ≠ w) :
    pureEulerObjective d load (fun i ↦ (z i+w i)/2) <
      (pureEulerObjective d load z + pureEulerObjective d load w) / 2 := by
  let mid (i : Fin r) := (z i + w i)/2
  have hlin (α : InnerWeights r d) :
      colorLogParameter α mid = (colorLogParameter α z + colorLogParameter α w)/2 := by
    unfold colorLogParameter mid
    simp_rw [← mul_div_assoc, mul_add]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    ring
  have hle (α : InnerWeights r d) :
      binaryPotential (colorLogParameter α mid) ≤
        (binaryPotential (colorLogParameter α z) + binaryPotential (colorLogParameter α w)) / 2 := by
    rw [hlin]
    exact binaryPotential_midpoint_le (colorLogParameter_neg hd hz α) (colorLogParameter_neg hd hw α)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hstrict :
      binaryPotential (colorLogParameter (pureColor d i) mid) <
        (binaryPotential (colorLogParameter (pureColor d i) z) +
          binaryPotential (colorLogParameter (pureColor d i) w)) / 2 := by
    simp_rw [colorLogParameter_pure hd]
    exact binaryPotential_midpoint_lt (hz i) (hw i) hi
  have hp := Finset.sum_lt_sum (s := Finset.univ) (fun α _ ↦ hle α)
    ⟨pureColor d i, Finset.mem_univ _, hstrict⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hp
  have hl : (∑ i, load i * (-mid i)) =
      ((∑ i, load i * (-z i)) + ∑ i, load i * (-w i)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [mid]; ring
  change pureEulerObjective d load mid <
    (pureEulerObjective d load z + pureEulerObjective d load w) / 2
  unfold pureEulerObjective pureEulerPressure
  rw [hl]
  linarith only [hp]

theorem existsUnique_pureEuler_min {r d : ℕ} (hd : 0 < d) {load : Fin r → ℝ}
    (hload : ∀ i, 0 < load i) :
    ∃! z : Fin r → ℝ, (∀ i, z i < 0) ∧ ∀ w : Fin r → ℝ,
      (∀ i, w i < 0) → pureEulerObjective d load z ≤ pureEulerObjective d load w := by
  obtain ⟨z, hz, hmin⟩ := exists_pureEuler_min hd hload
  refine ⟨z, ⟨hz,hmin⟩, fun w hw ↦ ?_⟩
  have he := le_antisymm (hmin w hw.1) (hw.2 z hz)
  by_contra hne
  have hlt := pureEulerObjective_midpoint_lt (load := load) hd hz hw.1 (Ne.symm hne)
  have hl := hmin (fun i ↦ (z i+w i)/2) (fun i ↦ by linarith [hz i, hw.1 i])
  linarith only [he, hlt, hl]


noncomputable def pureEulerLoad {r : ℕ} (d : ℕ) (z : Fin r → ℝ) (i : Fin r) : ℝ :=
  ∑ α : InnerWeights r d, ((α.val i : ℝ) / d) * binaryDensity (colorLogParameter α z)

/-- Differentiating in a pure-color log coordinate gives its expected
load at an interior saddle. -/
theorem pureEulerLoad_eq_of_min {r d : ℕ} (hd : 0 < d) {load z : Fin r → ℝ}
    (hz : ∀ i, z i < 0)
    (hmin : ∀ w : Fin r → ℝ, (∀ i, w i < 0) →
      pureEulerObjective d load z ≤ pureEulerObjective d load w) :
    ∀ i, pureEulerLoad d z i = load i := by
  classical
  intro i
  let shift (t : ℝ) (j : Fin r) := z j + if j = i then t else 0
  have hLinear (α : InnerWeights r d) (t : ℝ) :
      colorLogParameter α (shift t) = colorLogParameter α z + ((α.val i : ℝ) / d) * t := by
    unfold colorLogParameter shift
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hPressure (α : InnerWeights r d) :
      HasDerivAt (fun t ↦ binaryPotential (colorLogParameter α (shift t)))
        (((α.val i : ℝ) / d) * binaryDensity (colorLogParameter α z)) 0 := by
    simp_rw [hLinear]
    have harg := ((hasDerivAt_id (0 : ℝ)).const_mul ((α.val i : ℝ) / d)).const_add (colorLogParameter α z)
    have hp : HasDerivAt binaryPotential (binaryDensity (colorLogParameter α z))
        ((fun t : ℝ ↦ colorLogParameter α z + ((α.val i : ℝ) / d) * t) 0) := by
      simp only [mul_zero, add_zero]
      exact hasDerivAt_binaryPotential (colorLogParameter_neg hd hz α)
    simpa only [Function.comp_def, id_eq, mul_one, one_mul, mul_comm] using hp.comp 0 harg
  have hLoads (t : ℝ) : (∑ j, load j * (-shift t j)) = (∑ j, load j * (-z j)) - load i * t := by
    simp [shift, mul_add, mul_ite, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  have hLoadsDeriv : HasDerivAt (fun t ↦ ∑ j, load j * (-shift t j)) (-load i) 0 := by
    simp_rw [hLoads]
    convert (hasDerivAt_const (0 : ℝ) (∑ j, load j * (-z j))).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (load i)) using 1
    · funext t
      rfl
    · simp
  have hderiv : HasDerivAt (fun t ↦ pureEulerObjective d load (shift t))
      (pureEulerLoad d z i - load i) 0 := by
    unfold pureEulerObjective pureEulerPressure pureEulerLoad
    exact (HasDerivAt.fun_sum fun α _ ↦ hPressure α).add hLoadsDeriv
  have hlocal : IsLocalMin (fun t ↦ pureEulerObjective d load (shift t)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, pureEulerObjective d load (shift 0) ≤ pureEulerObjective d load (shift t)
    have hcap : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Iio (-z i) := Iio_mem_nhds (by linarith [hz i])
    filter_upwards [hcap] with t ht
    have hshift₀ : shift 0 = z := by funext j; simp [shift]
    rw [hshift₀]
    apply hmin
    intro j
    by_cases hj : j = i
    · subst j
      have ht' : t < -z i := ht
      simp [shift]
      linarith
    · simpa [shift, hj] using hz j
  exact sub_eq_zero.mp (hlocal.hasDerivAt_eq_zero hderiv)

theorem pureEuler_min_of_load_eq {r d : ℕ} (hd : 0 < d) {load z w : Fin r → ℝ}
    (hz : ∀ i, z i < 0) (hw : ∀ i, w i < 0)
    (hload : ∀ i, pureEulerLoad d z i = load i) :
    pureEulerObjective d load z ≤ pureEulerObjective d load w := by
  have he (α : InnerWeights r d) :
      colorLogParameter α w - colorLogParameter α z =
        ∑ i, ((α.val i : ℝ) / d) * (w i - z i) := by
    unfold colorLogParameter
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hp (α : InnerWeights r d) :=
    binaryPotential_support (colorLogParameter_neg hd hz α) (colorLogParameter_neg hd hw α)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun α _ ↦ hp α
  rw [Finset.sum_add_distrib] at hsum
  have hmix :
      (∑ α : InnerWeights r d, binaryDensity (colorLogParameter α z) *
        (colorLogParameter α w - colorLogParameter α z)) = ∑ i, load i * (w i - z i) := by
    simp_rw [he, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hload i, pureEulerLoad, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hmix] at hsum
  unfold pureEulerObjective pureEulerPressure
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hsum
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  linarith only [hsum]

/-- The exact degree-cap Euler product has a unique finite real saddle
for strictly positive loads in its pure-color coordinates. -/
theorem existsUnique_pureEuler_saddle {r d : ℕ} (hd : 0 < d) {load : Fin r → ℝ}
    (hload : ∀ i, 0 < load i) :
    ∃! z : Fin r → ℝ, (∀ i, z i < 0) ∧ ∀ i, pureEulerLoad d z i = load i := by
  obtain ⟨z, ⟨hz, hmin⟩, huniq⟩ := existsUnique_pureEuler_min hd hload
  exact ⟨z, ⟨hz, pureEulerLoad_eq_of_min hd hz hmin⟩,
    fun w hw ↦ huniq w ⟨hw.1, fun v hv ↦ pureEuler_min_of_load_eq hd hw.1 hv hw.2⟩⟩


noncomputable def affineColorLog {r d : ℕ} (α : InnerWeights (r+1) d)
    (u : ℝ) (v : Fin (r+1) → ℝ) : ℝ := u + ∑ i, (α.val i : ℝ) * v i

/-- The log-saddle equations in the gauge where the first spatial
variable is one. -/
def EulerSaddleEquations {r : ℕ} (d : ℕ) (target : Fin (r+1) → ℝ)
    (u : ℝ) (v : Fin (r+1) → ℝ) : Prop :=
  v 0 = 0 ∧ (∀ α : InnerWeights (r+1) d, affineColorLog α u v < 0) ∧
    ∀ i, (∑ α : InnerWeights (r+1) d, (α.val i : ℝ) *
      binaryDensity (affineColorLog α u v)) = target i

theorem eulerSaddleEquations_count {r d : ℕ} (hd : 0 < d) {target : Fin (r+1) → ℝ}
    {u n : ℝ} {v : Fin (r+1) → ℝ} (hs : EulerSaddleEquations d target u v)
    (ht : (∑ i, target i) = d * n) :
    (∑ α : InnerWeights (r+1) d, binaryDensity (affineColorLog α u v)) = n := by
  have hsum (α : InnerWeights (r+1) d) : (∑ i, (α.val i : ℝ)) = d := by
    exact_mod_cast (Finset.mem_piAntidiag.mp α.property).1
  have h := ht
  simp_rw [← hs.2.2] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul, hsum, ← Finset.mul_sum] at h
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') h

theorem existsUnique_eulerSaddleEquations {r d : ℕ} (hd : 0 < d) {target : Fin (r+1) → ℝ}
    (ht : ∀ i, 0 < target i) :
    ∃! w : ℝ × (Fin (r+1) → ℝ), EulerSaddleEquations d target w.1 w.2 := by
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨z, ⟨hz, hload⟩, huniq⟩ := existsUnique_pureEuler_saddle (r := r+1) hd
    (load := fun i ↦ target i / d) (fun i ↦ div_pos (ht i) hd₀)
  let u := z 0
  let v (i : Fin (r+1)) : ℝ := (z i - u) / d
  have hrec (i : Fin (r+1)) : u + (d : ℝ) * v i = z i := by
    dsimp [v]
    field_simp
    ring
  have hparam (a : InnerWeights (r+1) d) : colorLogParameter a z = affineColorLog a u v := by
    have h := (colorLogParameter_affine a u v).resolve_right hd.ne'
    simp_rw [hrec] at h
    exact h
  have hload_iff (z' : Fin (r+1) → ℝ) (i : Fin (r+1)) :
      pureEulerLoad d z' i = target i / d ↔
        (∑ a : InnerWeights (r+1) d, (a.val i : ℝ) * binaryDensity (colorLogParameter a z')) =
          target i := by
    unfold pureEulerLoad
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_left_inj' hd₀.ne'
  have hs : EulerSaddleEquations d target u v :=
    ⟨by simp [v, u], fun α ↦ hparam α ▸ colorLogParameter_neg hd hz α,
      fun i ↦ by
        simp_rw [← hparam]
        exact (hload_iff z i).1 (hload i)⟩
  refine ⟨(u,v), hs, fun ⟨u',v'⟩ hs' ↦ ?_⟩
  let z' (i : Fin (r+1)) := u' + (d : ℝ) * v' i
  have hparam' (a : InnerWeights (r+1) d) : colorLogParameter a z' = affineColorLog a u' v' :=
    (colorLogParameter_affine a u' v').resolve_right hd.ne'
  have hz' (i : Fin (r+1)) : z' i < 0 := by
    rw [← colorLogParameter_pure hd z' i, hparam']
    exact hs'.2.1 _
  have hload' (i : Fin (r+1)) : pureEulerLoad d z' i = target i / d := by
    apply (hload_iff z' i).2
    simp_rw [hparam']
    exact hs'.2.2 i
  have he := huniq z' ⟨hz',hload'⟩
  have hu : u' = u := by
    have h := congrFun he 0
    have hv₀ : v' 0 = 0 := hs'.1
    simpa [z', hv₀, u] using h
  refine Prod.ext hu ?_
  funext i
  have hi := congrFun he i
  change u' + (d : ℝ) * v' i = z i at hi
  apply mul_left_cancel₀ hd₀.ne'
  linarith only [hi,hrec i,hu]


noncomputable def binaryCurvature (z : ℝ) : ℝ :=
  Real.exp z / (1 - Real.exp z)^2

theorem hasDerivAt_binaryDensity {z : ℝ} (hz : z < 0) :
    HasDerivAt binaryDensity (binaryCurvature z) z := by
  have hp : 0 < 1 - Real.exp z := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz)
  have h := (Real.hasDerivAt_exp z).div
    ((hasDerivAt_const z (1 : ℝ)).sub (Real.hasDerivAt_exp z)) hp.ne'
  change HasDerivAt (fun x ↦ Real.exp x / (1 - Real.exp x)) _ z
  convert h using 1
  simp only [binaryCurvature, Pi.sub_apply, zero_sub]
  ring

noncomputable def pureEulerHessianQuadratic {r : ℕ} (d : ℕ) (z w : Fin r → ℝ) : ℝ :=
  ∑ α : InnerWeights r d, binaryCurvature (colorLogParameter α z) * (colorLogParameter α w)^2

theorem pureEulerHessianQuadratic_pos {r d : ℕ} (hd : 0 < d) {z w : Fin r → ℝ}
    (hz : ∀ i, z i < 0) (hw : w ≠ 0) :
    0 < pureEulerHessianQuadratic d z w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hi' : w i ≠ 0 := hi
  have hcurv (x : ℝ) (hx : x < 0) : 0 < binaryCurvature x :=
    div_pos (Real.exp_pos _) (pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hx)) _)
  unfold pureEulerHessianQuadratic
  refine Finset.sum_pos' (fun α _ ↦ mul_nonneg
    (hcurv _ (colorLogParameter_neg hd hz α)).le (sq_nonneg _)) ⟨pureColor d i, Finset.mem_univ _, ?_⟩
  simp_rw [colorLogParameter_pure hd]
  exact mul_pos (hcurv _ (hz i)) (sq_pos_of_ne_zero hi')

theorem hasDerivAt_pureEuler_directionalLoad {r d : ℕ} (hd : 0 < d) {z : Fin r → ℝ}
    (hz : ∀ i, z i < 0) (w : Fin r → ℝ) :
    HasDerivAt (fun t ↦ ∑ α : InnerWeights r d,
      binaryDensity (colorLogParameter α (fun i ↦ z i + t * w i)) * colorLogParameter α w)
      (pureEulerHessianQuadratic d z w) 0 := by
  unfold pureEulerHessianQuadratic
  apply HasDerivAt.fun_sum
  intro α _
  have hlinear (t : ℝ) :
      colorLogParameter α (fun i ↦ z i + t * w i) =
        colorLogParameter α z + t * colorLogParameter α w := by
    unfold colorLogParameter
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, add_div, ← mul_div_assoc]
    congr 1
    exact congrArg (fun x : ℝ ↦ x / d) (by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have harg := ((hasDerivAt_id (0 : ℝ)).mul_const (colorLogParameter α w)).const_add (colorLogParameter α z)
  have hdensity : HasDerivAt binaryDensity (binaryCurvature (colorLogParameter α z))
      ((fun t : ℝ ↦ colorLogParameter α z + t * colorLogParameter α w) 0) := by
    simpa only [zero_mul, add_zero] using hasDerivAt_binaryDensity (colorLogParameter_neg hd hz α)
  have h := ((hdensity.comp 0 harg).mul_const (colorLogParameter α w))
  simp_rw [hlinear]
  convert h using 1
  · funext t
    rfl
  · ring

end Foulkes.FixedScale
