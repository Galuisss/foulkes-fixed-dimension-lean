import Foulkes.FixedScale.BinaryArcAssembly
import Foulkes.FixedScale.BinaryPointComparison
import Foulkes.FixedScale.BinaryOuterPower
import Foulkes.FixedScale.BinarySaddleVariance

open Filter Topology
open scoped BigOperators

namespace Foulkes.FixedScale

/-- The full binary-region comparison for the actual plethysm
multiplicities. The saddle choices and both error sums are uniform
over the genuine grouped Fourier inversion. -/
theorem binary_actual_comparison_eventually_of_scale {r : ℕ} (s : CaseSequence r)
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c*(((s n).a : ℝ)/Real.log (s n).a)^2 ≤ (s n).m)
    (htail : Tendsto (fun n ↦ ((s n).tail : ℝ)/Real.sqrt (s n).m) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (s n).sourceMultiplicity < (s n).targetMultiplicity := by
  obtain ⟨g,hg,hm⟩ := hm
  let L := 1/Real.sqrt g
  have hL : 0 < L := by unfold L; positivity
  let M (n : ℕ) := Real.sqrt (s n).m
  let H (n : ℕ) := binaryInnerRadius (s n).a (M n)
  let D := max (binaryCompactDiameter+1) (1/binaryWideTilt)
  have hD : 0 < D := (one_div_pos.mpr binaryWideTilt_pos).trans_le (le_max_right _ _)
  have hD₁ : binaryCompactDiameter+1 ≤ D := le_max_left _ _
  have hD₂ : 1/binaryWideTilt ≤ D := le_max_right _ _
  have hMp (n : ℕ) : 0 < M n := Real.sqrt_pos.mpr ((s n).normal_m_pos (hn n))
  have hMt : Tendsto M atTop atTop := binary_scale_tendsto_atTop ha hn
  have ha' : Tendsto (fun n ↦ ((s n).a : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hlog := Real.tendsto_log_atTop.comp ha'
  have hsize : ∀ᶠ n in atTop, ((s n).a : ℝ) ≤ L*M n*Real.log (s n).a :=
    hm.mono (fun n hh ↦ (s n).a_le_sqrt_mul_log hg hh)
  obtain ⟨hH,hangle,hcubic⟩ := binary_radius_rates ha hn htail hL hsize
  obtain ⟨cb,hcb,hCalib⟩ := binarySaddle_exists_calibrated
  obtain ⟨cv,Cv,hcv,hCv,hVariance⟩ := binaryActual_saddle_variance
  let v := Real.sqrt cv
  let V := Real.sqrt Cv
  have hv := Real.sqrt_pos.mpr hcv
  have hV := Real.sqrt_pos.mpr hCv
  obtain ⟨A,ηu,hA,hηu,hInnerUp⟩ := binaryPairedIntegral_inner_upper_normalized v cb hv hcb
  obtain ⟨c,ηl,T,hc,hηl,hT,hInnerLo⟩ := binaryPairedIntegral_inner_lower_normalized v V cb hv hV hcb
  obtain ⟨B,k,hB,hk,hOuter⟩ := binaryCommonHeadValue_outer_power
  obtain ⟨q,hq⟩ := exists_nat_ge (8*L)
  let η := min 1 (min ηu ηl)
  have hη : 0 < η := lt_min zero_lt_one (lt_min hηu hηl)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηu' : η ≤ ηu := (min_le_right _ _).trans (min_le_left _ _)
  have hηl' : η ≤ ηl := (min_le_right _ _).trans (min_le_right _ _)
  let ε := c/2
  have hε : 0 < ε := by unfold ε; positivity
  have hcbmin : 0 < min (1/2) cb := lt_min (by norm_num) hcb
  have hK (n : ℕ) : 0 < (s n).tail := by
    have h := Finset.single_le_sum (f := fun i : Fin (r+1) ↦ (s n).rows i.succ.succ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    have hh : 2 ≤ (s n).rows (0 : Fin (r+1)).succ.succ := by exact_mod_cast (hn n).2.1
    exact (show 0 < (s n).rows (0 : Fin (r+1)).succ.succ by omega).trans_le h
  have hGeom : ∀ᶠ n in atTop, 4 ≤ M n ∧ ((s n).tail : ℝ) ≤ M n/4 ∧
      (s n).b ≤ 2*(s n).a ∧ M n ≤ (s n).a ∧ 4*(s n).tail ≤ (s n).a := by
    filter_upwards [hMt.eventually_ge_atTop 4,(tendsto_order.1 htail).2 (1/4) (by norm_num)] with n hM hK'
    have hK₄ : ((s n).tail : ℝ) ≤ M n/4 := by
      have hh := (div_lt_iff₀ (hMp n)).1 hK'
      linarith only [hh]
    have hKM : ((s n).tail : ℝ) ≤ M n := by linarith only [hK₄,hM]
    have hb := (s n).binary_b_le_twice (hn n) hKM
    have hMa : M n ≤ (s n).a := by
      apply (Real.sqrt_le_left (s n).a_pos.le).2
      nlinarith only [mul_le_mul_of_nonneg_left hb (s n).a_pos.le, (s n).two_m_le]
    exact ⟨hM,hK₄,by exact_mod_cast hb,hMa,by
      exact_mod_cast (show 4*((s n).tail : ℝ) ≤ (s n).a by linarith only [hMa,hK₄])⟩
  have hWindow : ∀ᶠ n in atTop, H n ≤ Real.pi ∧ T/(M n*Real.sqrt (M n)) ≤ H n ∧
      ∀ β : ℝ, 0 ≤ β → β*M n ≤ 4 → BinaryLocalSmall (s n).tail (s n).a (s n).b β (H n) (D*M n) η := by
    have hKη : 0 < η/4 := by positivity
    have hcub : 0 < η/D^3 := by positivity
    have hInv : Tendsto (fun n ↦ 4/M n) atTop (𝓝 0) := by
      simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero] using hMt.inv_tendsto_atTop.const_mul 4
    filter_upwards [hGeom,(tendsto_order.1 hH).2 (min Real.pi (η/2)) (lt_min Real.pi_pos (by positivity)),
      (tendsto_order.1 hInv).2 (η/2) (by positivity),(tendsto_order.1 htail).2 (η/4) hKη,
      (tendsto_order.1 hangle).2 η hη,(tendsto_order.1 hcubic).2 (η/D^3) hcub,
      hlog.eventually_ge_atTop (max 1 T)] with n hgeo hwin hI hsmall hAng hCub hlg
    change max 1 T ≤ Real.log (s n).a at hlg
    have hlog₁ : 1 ≤ Real.log (s n).a := (le_max_left _ _).trans hlg
    have hlogT : T ≤ (Real.log (s n).a)^2 := (le_max_right _ _).trans
      (hlg.trans (by simpa only [pow_one] using pow_le_pow_right₀ hlog₁ (show (1 : ℕ) ≤ 2 by decide)))
    refine ⟨hwin.le.trans (min_le_left _ _),
      div_le_div_of_nonneg_right hlogT (mul_nonneg (hMp n).le (Real.sqrt_nonneg _)),?_⟩
    intro β hβ hβM
    have hβ' : β ≤ 4/M n := (le_div_iff₀ (hMp n)).2 hβM
    have hH' : H n ≤ η/2 := hwin.le.trans (min_le_right _ _)
    have hΘ : β+H n ≤ η := by linarith only [hβ',hH',hI]
    have hTK : β*((s n).tail : ℝ) ≤ η := by
      refine (mul_le_mul_of_nonneg_right hβ' (Nat.cast_nonneg _)).trans ?_
      have he : (4/M n)*((s n).tail : ℝ) = 4*(((s n).tail : ℝ)/M n) := by ring
      rw [he]
      linarith only [hsmall]
    have hKM : ((s n).tail : ℝ)/(s n).a ≤ η := by
      refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hMp n) hgeo.2.2.2.1).trans ?_
      linarith only [hsmall,hη]
    have hCub' : ((s n).b : ℝ)*(D*M n)^3*(H n)^3 ≤ η := by
      have h := (lt_div_iff₀ (pow_pos hD _)).1 hCub
      nlinarith only [h]
    exact ⟨hΘ,hAng.le,hKM,hTK,hCub'⟩
  let N : ℝ := (q+10 : ℕ)
  have hN : 0 < N := by unfold N; positivity
  have hOuterBudget : ∀ᶠ n in atTop,
      N*Real.log (s n).a ≤ k*M n ∧ N*Real.log (s n).a ≤ k*(Real.log (s n).a)^4 ∧
      32*Real.pi*Real.exp 1*B ≤ ε*min (1/2) cb*((s n).a : ℝ) := by
    have hK' : 0 < k/N := div_pos hk hN
    have h1 := binary_log_pow_div_sqrt_scale_tendsto_zero ha hn 1
    have hEth : 0 < ε*min (1/2) cb := mul_pos hε hcbmin
    filter_upwards [hGeom,(tendsto_order.1 h1).2 (k/N) hK',hlog.eventually_ge_atTop (max 1 (N/k)),
      ha'.eventually_ge_atTop (32*Real.pi*Real.exp 1*B/(ε*min (1/2) cb))] with n hgeo hlim hlg hal
    change max 1 (N/k) ≤ Real.log (s n).a at hlg
    have hS : Real.sqrt (M n) ≤ M n := (Real.sqrt_le_left (hMp n).le).2 (by
      have h := mul_nonneg (hMp n).le (show 0 ≤ M n-1 by linarith only [hgeo.1])
      nlinarith only [h])
    have hLogDiv : Real.log (s n).a/Real.sqrt (M n) ≤ k/N := by simpa only [pow_one] using hlim.le
    have hle := (div_le_iff₀ (Real.sqrt_pos.mpr (hMp n))).1 hLogDiv
    have hle' := mul_le_mul_of_nonneg_right hle hN.le
    rw [show k/N*Real.sqrt (M n)*N = k*Real.sqrt (M n) by field_simp [hN.ne']] at hle'
    have hlog₁ : 1 ≤ Real.log (s n).a := (le_max_left _ _).trans hlg
    have hN' : N ≤ k*Real.log (s n).a := by
      have hh := (div_le_iff₀ hk).1 ((le_max_right _ _).trans hlg)
      linarith only [hh]
    refine ⟨by linarith only [hle',mul_le_mul_of_nonneg_left hS hk.le],?_,?_⟩
    · calc
        _ ≤ k*(Real.log (s n).a)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hN' (s n).log_a_pos.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog₁ (by decide)) hk.le
    · have hh := (div_le_iff₀ hEth).1 hal
      linarith only [hh]
  have hA' : 0 ≤ (A+ε)/(2*Real.pi) := by positivity
  have hc' : 0 < ε/(2*Real.pi) := by positivity
  have hA₀ : 0 < binaryCompactDiameter := by linarith only [binaryCompactDiameter_lower]
  refine binary_actual_comparison_eventually_of_points s hn htail hA' hc' (by norm_num : (0 : ℝ) ≤ 4)
    hA₀ binaryWideTilt_pos ?_
  filter_upwards [hGeom,hWindow,hOuterBudget,hsize] with n hgeo hwin hout hsize'
  let x := s n
  have hM₄ : 4 ≤ M n := hgeo.1
  have hKM : (x.tail : ℝ) ≤ M n/4 := hgeo.2.1
  have hba : x.b ≤ 2*x.a := hgeo.2.2.1
  have hMa : M n ≤ x.a := hgeo.2.2.2.1
  have ha₄ : 4*x.tail ≤ x.a := hgeo.2.2.2.2
  have ha₂ : 2*x.tail ≤ x.a := by omega
  have hab : x.a < x.b := (hn n).2.2.1
  have hMb : M n ≤ x.b := hMa.trans (by exact_mod_cast hab.le)
  have hab₂ : x.a ≤ 2*x.b := by omega
  have hH₀ : 0 ≤ H n := div_nonneg (sq_nonneg _) (mul_nonneg (hMp n).le (Real.sqrt_nonneg _))
  have hR : 0 < D*M n := mul_pos hD (hMp n)
  have hKM' : (x.tail : ℝ) ≤ M n/2 := by linarith only [hKM,hM₄]
  have hVscale : v*(M n*Real.sqrt (M n)) ≤ Real.sqrt (cv*(M n)^3) :=
    (binary_sqrt_variance_bounds (hMp n).le hcv.le hcv.le le_rfl le_rfl).1
  intro m₀ hm₀ rows₀ hr₀ hlong₀ hJ₀
  obtain ⟨β,hβ,hβM,hreg,hcase⟩ := hCalib x hM₄ (Real.sq_sqrt ((x.normal_m_pos (hn n)).le)) hKM hMa ha₄ hba hm₀ hr₀
  have hsmall := hwin.2.2 β hβ hβM
  have hβK : β*(x.tail : ℝ) ≤ 1 := hsmall.tilt_tail.trans hη₁
  have hβlt : β = 0 ∨ cb/(M n*Real.sqrt (M n)) ≤ β := hcase.imp And.left (fun h ↦ h.2.1)
  have hwide : ((x.a+x.b+x.tail : ℕ) : ℝ) ≤ D*M n ∨ 1 ≤ (D*M n)*β := by
    rcases hreg with h | h
    · left
      rw [Nat.cast_add]
      have hh := mul_le_mul_of_nonneg_right hD₁ (hMp n).le
      nlinarith only [h,hKM,hM₄,hh]
    · right
      have h' := (div_le_iff₀ binaryWideTilt_pos).1 hD₂
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ D from hD.le)
      nlinarith only [h',hh]
  have hreg' : ((x.b+x.a : ℕ) : ℝ) ≤ binaryCompactDiameter*M n ∨ binaryWideTilt ≤ β*M n := by
    simpa only [add_comm x.b x.a] using hreg
  have hβlog : β*(x.b : ℝ) ≤ (q : ℝ)*Real.log x.a := by
    have hb : (x.b : ℝ) ≤ 2*x.a := by exact_mod_cast hba
    have haBound := hsize'
    have hmul := mul_le_mul_of_nonneg_left haBound hβ
    have hLM := mul_le_mul_of_nonneg_right hβM (show 0 ≤ L*Real.log x.a from mul_nonneg hL.le x.log_a_pos.le)
    have hBB := mul_le_mul_of_nonneg_left hb hβ
    have hq' := mul_le_mul_of_nonneg_right hq x.log_a_pos.le
    nlinarith only [hmul,hLM,hBB,hq']
  have hVar {i j d n' : ℕ} {m : Fin x.tail → ℕ} {rows : BinarySmallShapes x.tail}
      (hm : m ∈ binarySmallCountSet x.tail i j) (hr : rows ∈ binarySmallShapeSet m)
      (hd : 4*x.tail ≤ d) (hn' : x.tail ≤ n') (hMd : M n ≤ d) (hMn : M n ≤ n') (hdn : d ≤ 2*n')
      (hreg_d : ((d+n' : ℕ) : ℝ) ≤ binaryCompactDiameter*M n ∨ binaryWideTilt ≤ β*M n) :=
    hVariance (by omega : 3*x.tail ≤ d) hn' hm hr hM₄ hKM' hMd
      (by have hh := (binaryZeroColor_slots hMn hKM' hdn hm).1; linarith only [hh]) hβ hβM hreg_d
  have hna : x.tail ≤ x.a := by omega
  have hVar₀ := hVar hm₀ hr₀ ha₄ (hna.trans hab.le) hMa hMb hab₂ hreg
  have hVbounds := binary_sqrt_variance_bounds (hMp n).le hcv.le hCv.le hVar₀.1 hVar₀.2
  have hInner := hInnerLo x (hK n) ha₂ hab hm₀ hr₀ hlong₀ hJ₀ (hMp n) hβ hH₀ hR
    (hsmall.mono hηl') hwide hwin.2.1 hcase hVbounds.1 hVbounds.2
  apply binaryPrincipalPoint_of_arcs x (hn n) (hK n) ha₂ hm₀ hr₀ hlong₀ hJ₀ (hMp n) rfl hβ hβM hβK hreg hA.le hc hInner
  · intro i j m hm rows hr
    have hVQ := hVar hm hr ha₄ (hna.trans hab.le) hMa hMb hab₂ hreg
    have hVF := hVar hm hr (ha₄.trans hab.le) hna hMb hMa hba hreg'
    exact hInnerUp x (hK n) ha₂ hm hr (hMp n) hβ hH₀ hR (hsmall.mono hηu') hwide hβlt hβK
      hVscale hVQ.1 hVF.1
  · intro i j m hm rows hr hJ
    have ha₁ : (1 : ℝ) ≤ x.a := by exact_mod_cast (show 1 ≤ x.a by have := x.a_ge_two; omega)
    exact binaryPairedContour_outer_relative x (hn n) (hK n) hba hm hr hJ hM₄ hMa hcb hε hB.le hβ hβM hβK
      hβlog hβlt hH₀ hwin.1 hout.2.2
      (fun θ hθ hπ ↦ hOuter ha₁ hM₄ hMa hMa hMb hab₂ hba hKM' hβ hβM hreg hout.1 hout.2.1 hθ hπ hm rows)
      (fun θ hθ hπ ↦ hOuter ha₁ hM₄ hMa hMb hMa hba hab₂ hKM' hβ hβM hreg' hout.1 hout.2.1 hθ hπ hm rows)

end Foulkes.FixedScale
