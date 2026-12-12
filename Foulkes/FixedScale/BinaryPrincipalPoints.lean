import Foulkes.FixedScale.BinaryInversionSummation
import Foulkes.FixedScale.BinaryLongWeightedSum
import Foulkes.FixedScale.BinaryLongHeads
import Foulkes.FixedScale.BinaryShortWeightedSum

open scoped BigOperators Classical
open Filter Topology

namespace Foulkes.FixedScale

open Parts

/-- Bounds supplied by the saddle at one principal group. The same
point is used to estimate the other groups, and their actual Fourier
coefficients are independent of the tilt. -/
structure BinaryPrincipalPoint {r : ℕ} (x : Configuration r) {m₀ : Fin x.tail → ℕ}
    {rows₀ : BinarySmallShapes x.tail} (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀)
    (A c B A₀ b₀ : ℝ) where
  β : ℝ
  U : ℝ
  tilt_nonneg : 0 ≤ β
  scale_pos : 0 < U
  tilt_bound : β*Real.sqrt x.m ≤ B
  tilt_tail_bound : β*(x.tail : ℝ) ≤ 1
  tilt_regime : (((x.a+x.b : ℕ) : ℝ) ≤ A₀*Real.sqrt x.m ∨ b₀ ≤ β*Real.sqrt x.m)
  lower : c*U*binaryLocalDisplacementWeight x.a x.b β hrows₀*
    ‖binaryCommonHeadValue x.a x.b m₀ rows₀ β 0‖ ≤ x.binaryRealTerm 0 0 m₀ rows₀ 0
  upper : ∀ i j : ℕ, ∀ m ∈ binarySmallCountSet x.tail i j, ∀ rows,
    ∀ hrows : rows ∈ binarySmallShapeSet m,
    |x.binaryRealTerm i j m rows 0| ≤
      A*(1+(i+j : ℕ))*U*binaryLocalDisplacementWeight x.a x.b β hrows*
      max ‖binaryCommonHeadValue x.a x.b m rows β 0‖ ‖binaryCommonHeadValue x.b x.a m rows β 0‖

def BinaryPrincipalPoints {r : ℕ} (x : Configuration r) (A c B A₀ b₀ : ℝ) : Prop :=
  ∀ m₀ ∈ binarySmallCountSet x.tail 0 0, ∀ rows₀,
    ∀ hrows₀ : rows₀ ∈ binarySmallShapeSet m₀,
    9*x.tail ≤ 10*(∑ v, m₀ v) → 0 < binaryCommonDisplacement hrows₀ →
    Nonempty (BinaryPrincipalPoint x hrows₀ A c B A₀ b₀)

private theorem binaryReferenceSlope_pos_configuration {r : ℕ} {x : Configuration r}
    (hab : x.a < x.b) {β : ℝ} (hβ : 0 ≤ β) : 0 < binaryReferenceSlope β x.a x.b := by
  have hgap : (x.a : ℝ) < x.b := by exact_mod_cast hab
  have hb := x.a_pos.trans hgap
  exact (div_pos (sub_pos.mpr hgap) (by positivity)).trans_le
    (binaryReferenceSlope_lower hβ x.a_pos hgap.le)

private theorem binaryPrincipalRealTerm_nonneg {r : ℕ} {x : Configuration r} (hK : 0 < x.tail)
    (hab : x.a < x.b) (ha : 2*x.tail ≤ x.a) {A c B A₀ b₀ : ℝ} (hc : 0 < c)
    (hpoints : BinaryPrincipalPoints x A c B A₀ b₀) {m : Fin x.tail → ℕ}
    (hm : m ∈ binarySmallCountSet x.tail 0 0) {rows : BinarySmallShapes x.tail}
    (hrows : rows ∈ binarySmallShapeSet m) (hlong : 9*x.tail ≤ 10*(∑ v, m v)) :
    0 ≤ x.binaryRealTerm 0 0 m rows 0 := by
  rcases (binaryCommonDisplacement_nonneg hK hm hrows hlong).eq_or_lt with hJ | hJ
  · have hz := binaryPairedContourIntegral_eq_zero_of_displacement_eq_zero hK ha hab.le hm hrows hlong hJ.symm
      (show (0 : ℝ) ≤ 0 from le_rfl) (binaryShiftedFrequency (binarySchurFrequency x.rows) 0 0)
    simp only [Configuration.binaryRealTerm,hz,Complex.zero_re,le_refl]
  · obtain ⟨p⟩ := hpoints m hm rows hrows hlong hJ
    have hW := binaryLocalDisplacementWeight_long_pos hrows hlong hJ
      (binaryReferenceSlope_pos_configuration hab p.tilt_nonneg)
    exact (show 0 ≤ c*p.U*binaryLocalDisplacementWeight x.a x.b p.β hrows*
      ‖binaryCommonHeadValue x.a x.b m rows p.β 0‖ from by
      exact mul_nonneg (mul_nonneg (mul_nonneg hc.le p.scale_pos.le) hW.le) (norm_nonneg _)).trans p.lower

private theorem binaryPrincipal_term_le_mass {r : ℕ} {x : Configuration r} (hK : 0 < x.tail)
    (hab : x.a < x.b) (ha : 2*x.tail ≤ x.a) {A c B A₀ b₀ : ℝ} (hc : 0 < c)
    (hpoints : BinaryPrincipalPoints x A c B A₀ b₀) {m : Fin x.tail → ℕ}
    (hm : m ∈ binarySmallCountSet x.tail 0 0) {rows : BinarySmallShapes x.tail}
    (hrows : rows ∈ binarySmallShapeSet m) (hlong : 9*x.tail ≤ 10*(∑ v, m v)) :
    x.binaryRealTail 0 0 rows*x.binaryRealTerm 0 0 m rows 0 ≤ x.binaryPrincipalMass := by
  unfold Configuration.binaryPrincipalMass
  refine (Finset.single_le_sum (f := fun rows ↦ x.binaryRealTail 0 0 rows*x.binaryRealTerm 0 0 m rows 0)
    (fun y hy ↦ mul_nonneg (x.binaryRealTail_nonneg 0 0 hy)
      (binaryPrincipalRealTerm_nonneg hK hab ha hc hpoints hm hy hlong)) hrows).trans ?_
  apply Finset.single_le_sum _ (Finset.mem_filter.mpr ⟨hm,hlong⟩)
  intro m' hm'
  have hp := Finset.mem_filter.mp hm'
  exact Finset.sum_nonneg (fun y hy ↦ mul_nonneg (x.binaryRealTail_nonneg 0 0 hy)
    (binaryPrincipalRealTerm_nonneg hK hab ha hc hpoints hp.1 hy hp.2))

private theorem binaryPrincipal_base_certificate {r : ℕ} {x : Configuration r} (hK : 0 < x.tail)
    (hk : 2 ≤ x.k) :
    ∃ m ∈ binarySmallCountSet x.tail 0 0, ∃ rows, ∃ hrows : rows ∈ binarySmallShapeSet m,
      (∑ v, m v) = x.tail ∧ x.binaryRealTail 0 0 rows = 1 ∧ 0 < binaryCommonDisplacement hrows := by
  let tail (h : Fin (r+1)) := x.rows h.succ.succ
  have ht : (∑ h, tail h) = x.tail := rfl
  have ht' : Antitone tail := fun a b h ↦ x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr h))
  obtain ⟨m,hm,rows,hrows,hl,hc⟩ := binaryPrincipal_base_exists hK ht' ht
  have hl' : 9*x.tail ≤ 10*(∑ v, m v) := by omega
  have hJ := binaryPrincipal_matched_displacement_pos hK ht' ht (by exact_mod_cast hk) hm hrows hl'
    (hc.trans_ne (by norm_num))
  refine ⟨m,hm,rows,hrows,hl,?_,hJ⟩
  rw [binaryCommonTailCoefficient_eq_int] at hc
  unfold Configuration.binaryRealTail
  exact_mod_cast (show binaryCommonTailCoefficientInt tail 0 0 rows = 1 by exact_mod_cast hc)

theorem binaryPrincipalMass_pos_of_points {r : ℕ} {x : Configuration r} (hK : 0 < x.tail)
    (hn : x.Normal) (ha : 2*x.tail ≤ x.a) {A c B A₀ b₀ : ℝ} (hc : 0 < c)
    (hpoints : BinaryPrincipalPoints x A c B A₀ b₀) : 0 < x.binaryPrincipalMass := by
  obtain ⟨m,hm,rows,hrows,hl,hw,hJ⟩ := binaryPrincipal_base_certificate hK hn.2.1
  have hlong : 9*x.tail ≤ 10*(∑ v, m v) := by omega
  obtain ⟨p⟩ := hpoints m hm rows hrows hlong hJ
  have hW := binaryLocalDisplacementWeight_long_pos hrows hlong hJ
    (binaryReferenceSlope_pos_configuration hn.2.2.1 p.tilt_nonneg)
  have hQ := (binaryCommonHeadValue_at_real_eq_norm (b := x.b) hK ha hm hrows p.tilt_nonneg).2
  have hp : 0 < x.binaryRealTerm 0 0 m rows 0 :=
    (mul_pos (mul_pos (mul_pos hc p.scale_pos) hW) hQ).trans_le p.lower
  have hmass := binaryPrincipal_term_le_mass hK hn.2.2.1 ha hc hpoints hm hrows hlong
  rw [hw,one_mul] at hmass
  exact hp.trans_le hmass

/-- The full long sum at fixed exterior degrees is controlled by
the actual principal mass, with the factor for the added boxes. -/
theorem binaryLongMass_le_of_points (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r i j : ℕ} {x : Configuration r}, 0 < x.tail → 4*x.tail ≤ x.a →
      x.Normal → x.b ≤ 2*x.a → Real.sqrt x.m ≤ x.a →
      ∀ {A c A₀ b₀ : ℝ}, 0 ≤ A → 0 < c → BinaryPrincipalPoints x A c B A₀ b₀ →
      x.binaryLongMass i j abs ≤
        (A/c)*(1+(i+j : ℕ))*(C*(x.tail : ℝ)/Real.sqrt x.m)^(i+j)*x.binaryPrincipalMass := by
  obtain ⟨C,hC,hhead⟩ := binaryLong_max_head_le B hB
  refine ⟨C,hC,?_⟩
  intro r i j x hK ha hn hba hMa A c A₀ b₀ hA hc hpoints
  let tail (h : Fin (r+1)) := x.rows h.succ.succ
  have ht : Antitone tail := fun u v h ↦ x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr h))
  have hb := hn.2.2.1
  have ha₂ : 2*x.tail ≤ x.a := by omega
  let M := Real.sqrt x.m
  let W (m : Fin x.tail → ℕ) (rows : BinarySmallShapes x.tail) :=
    if 9*x.tail ≤ 10*(∑ v, m v) then |x.binaryRealTerm i j m rows 0| else 0
  let P (m : Fin x.tail → ℕ) (rows : BinarySmallShapes x.tail) :=
    if 9*x.tail ≤ 10*(∑ v, m v) then x.binaryRealTerm 0 0 m rows 0 else 0
  let E := (A/c)*(1+(i+j : ℕ))*(C*(x.tail : ℝ)/M)^(i+j)
  have hM : 0 < M := Real.sqrt_pos.mpr (x.a_pos.trans hn.1)
  have hE : 0 ≤ E := by unfold E; positivity
  have hP (m : Fin x.tail → ℕ) (hm : m ∈ binarySmallCountSet x.tail 0 0)
      (rows : BinarySmallShapes x.tail) (hrows : rows ∈ binarySmallShapeSet m) : 0 ≤ P m rows := by
    unfold P
    split_ifs with hlong
    · exact binaryPrincipalRealTerm_nonneg hK hb ha₂ hc hpoints hm hrows hlong
    · exact le_rfl
  have h := binaryLong_weighted_sum_le (i := i) (j := j) hK tail ht hE W P hP
  suffices hs : (∑ m ∈ binarySmallCountSet x.tail i j, ∑ rows ∈ binarySmallShapeSet m,
      (binaryCommonTailCoefficientInt tail i j rows : ℝ)*W m rows) ≤
        E*(∑ m ∈ binarySmallCountSet x.tail 0 0, ∑ rows ∈ binarySmallShapeSet m,
          (binaryCommonTailCoefficientInt tail 0 0 rows : ℝ)*P m rows) by
    simpa only [Configuration.binaryLongMass,Configuration.binaryPrincipalMass,
      Configuration.binaryRealTail,Finset.sum_filter,W,P,mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,id_eq] using hs
  apply h
  intro m hm rows hrows τ hτ σ hσ hτρ hστ hσ'
  let m' := binaryUpdateFirstCounts hK m (i+j)
  let rows' := binaryUpdateFirstShapes hK rows σ
  have hσsum : σ ∈ binaryPartitionSet x.tail (m ⟨0,hK⟩+i+j) := by simpa only [add_right_comm] using hσ
  obtain ⟨hm',hrows'⟩ := binaryUpdateFirst_mem hK hm hrows hσsum
  let R := (binaryStandardCount ⟨rows ⟨0,hK⟩,hτρ.sorted⟩ : ℝ)/(binaryStandardCount ⟨σ,hσ'⟩ : ℝ)
  have hR : 0 ≤ R := by unfold R; positivity
  by_cases hlong : 9*x.tail ≤ 10*(∑ v, m v)
  · have hlong' : 9*x.tail ≤ 10*(∑ v, m' v) := by
      unfold m'
      rw [binaryUpdateFirstCounts_total]
      omega
    rw [show W m rows = |x.binaryRealTerm i j m rows 0| by simp only [W,ite_eq_left hlong],
      show P m' rows' = x.binaryRealTerm 0 0 m' rows' 0 by simp only [P,ite_eq_left hlong']]
    rcases (binaryCommonDisplacement_nonneg hK hm hrows hlong).eq_or_lt with hJ | hJ
    · have hz := binaryPairedContourIntegral_eq_zero_of_displacement_eq_zero hK ha₂ hb.le hm hrows hlong hJ.symm
        (show (0 : ℝ) ≤ 0 from le_rfl) (binaryShiftedFrequency (binarySchurFrequency x.rows) i j)
      simp only [Configuration.binaryRealTerm,hz,Complex.zero_re,abs_zero]
      exact mul_nonneg (mul_nonneg hE hR) (binaryPrincipalRealTerm_nonneg hK hb ha₂ hc hpoints hm' hrows' hlong')
    · have hle (k : Fin x.tail) := (hτρ.below k).trans (hστ.below k)
      have hJ' := hJ.trans_le (binaryCommonDisplacement_mono_updateFirst hK hrows hσsum hm hle)
      obtain ⟨p⟩ := hpoints m' hm' rows' hrows' hlong' hJ'
      let U := p.U
      let Q := ‖binaryCommonHeadValue x.a x.b m' rows' p.β 0‖
      let f := (C*(x.tail : ℝ)/M)^(i+j)
      let a := A*(1+(i+j : ℕ))*U
      let W₀ := binaryLocalDisplacementWeight x.a x.b p.β hrows
      let W₁ := binaryLocalDisplacementWeight x.a x.b p.β hrows'
      have hδ := binaryReferenceSlope_pos_configuration hb p.tilt_nonneg
      have hW := binaryLocalDisplacementWeight_mono_updateFirst hK hrows hσsum hm hlong hle hδ.le
      have hW₀ := binaryLocalDisplacementWeight_long_pos hrows hlong hJ hδ
      have ha₀ : 0 ≤ a := mul_nonneg (mul_nonneg hA (by positivity)) p.scale_pos.le
      have hB₀ := p.tilt_tail_bound.trans (by norm_num : (1 : ℝ) ≤ 2)
      have hbnd := hhead hK ha hb hba hm hrows hlong hσsum hle p.tilt_nonneg hM hMa p.tilt_bound hB₀
      calc
        _ ≤ _ := p.upper i j m hm rows hrows
        _ ≤ a*W₁*(f*R*Q) := mul_le_mul (mul_le_mul_of_nonneg_left hW ha₀) hbnd ((norm_nonneg _).trans (le_max_left _ _))
          (mul_nonneg ha₀ (hW₀.le.trans hW))
        _ = (E*R)*(c*U*W₁*Q) := by
          unfold E a f
          field_simp [hc.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left p.lower (mul_nonneg hE hR)
  · rw [show W m rows = 0 by simp only [W,ite_eq_right hlong]]
    exact mul_nonneg (mul_nonneg hE hR) (hP m' hm' rows' hrows')

/-- The full short sum at fixed exterior degrees is bounded by the
single all-degree-one principal group, and hence by the principal mass. -/
theorem binaryShortMass_le_of_points (B A₀ b₀ : ℝ) (hB : 0 ≤ B) (hA₀ : 0 < A₀) (hb₀ : 0 < b₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ {r i j : ℕ} {x : Configuration r}, 0 < x.tail → 4*x.tail ≤ x.a →
      x.Normal → x.b ≤ 2*x.a → Real.sqrt x.m ≤ x.a → (x.tail : ℝ) ≤ Real.sqrt x.m →
      ∀ {A c : ℝ}, 0 ≤ A → 0 < c → BinaryPrincipalPoints x A c B A₀ b₀ →
      x.binaryShortMass i j abs ≤
        (2*A/c)*(1+(i+j : ℕ))*(x.tail : ℝ)^2*D^x.tail*
          ((x.tail : ℝ)/Real.sqrt x.m)^((x.tail+9)/10)*x.binaryPrincipalMass := by
  obtain ⟨D,hD,hshort⟩ := binaryShort_real_weighted_sum_le A₀ B b₀ hA₀ hB hb₀
  refine ⟨D,hD,?_⟩
  intro r i j x hK ha hn hba hMa hKM A c hA hc hpoints
  let tail (h : Fin (r+1)) := x.rows h.succ.succ
  have ht : Antitone tail := fun u v h ↦ x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr h))
  have hab := hn.2.2.1
  have ha₂ : 2*x.tail ≤ x.a := by omega
  have hb₂ := ha₂.trans hab.le
  have hab₂ : x.a ≤ 2*x.b := by omega
  obtain ⟨m₀,hm₀,rows₀,hrows₀,hl₀,hw₀,hJ₀⟩ := binaryPrincipal_base_certificate hK hn.2.1
  have hlong₀ : 9*x.tail ≤ 10*(∑ v, m₀ v) := by omega
  obtain ⟨p⟩ := hpoints m₀ hm₀ rows₀ hrows₀ hlong₀ hJ₀
  have hmass := binaryPrincipal_term_le_mass hK hab ha₂ hc hpoints hm₀ hrows₀ hlong₀
  rw [hw₀,one_mul] at hmass
  have hw₀' : binaryCommonTailCoefficient tail 0 0 rows₀ = 1 := by
    rw [binaryCommonTailCoefficient_eq_int]
    unfold Configuration.binaryRealTail at hw₀
    have he : binaryCommonTailCoefficientInt tail 0 0 rows₀ = 1 := by exact_mod_cast hw₀
    rw [he,Int.cast_one]
  have hBase := binaryPrincipal_full_slot_weights hK ht rfl hm₀ hl₀ hrows₀ (hw₀'.trans_ne (by norm_num))
  let M := Real.sqrt x.m
  let S := (binarySmallCountSet x.tail i j).filter (fun m ↦ 10*(∑ v, m v) < 9*x.tail)
  let Q := ‖binaryCommonHeadValue x.a x.b m₀ rows₀ p.β 0‖
  let W := binaryLocalDisplacementWeight x.a x.b p.β hrows₀
  let E := A*(1+(i+j : ℕ))*p.U*((x.tail : ℝ)^2*W)
  let L := D^x.tail*((x.tail : ℝ)/M)^((x.tail+9)/10)
  let F := (2*A/c)*(1+(i+j : ℕ))*(x.tail : ℝ)^2*D^x.tail*((x.tail : ℝ)/M)^((x.tail+9)/10)
  have hM : 0 < M := Real.sqrt_pos.mpr (x.a_pos.trans hn.1)
  have hMb : M ≤ x.b := hMa.trans (by exact_mod_cast hab.le)
  have hδ := binaryReferenceSlope_pos_configuration hab p.tilt_nonneg
  have hW := binaryLocalDisplacementWeight_long_pos hrows₀ hlong₀ hJ₀ hδ
  have hF : 0 ≤ F := by unfold F; positivity
  have hE : 0 ≤ E := by
    unfold E
    exact mul_nonneg (mul_nonneg (mul_nonneg hA (by positivity)) p.scale_pos.le)
      (mul_nonneg (sq_nonneg _) hW.le)
  let H (a b : ℕ) (m : Fin x.tail → ℕ) (rows : BinarySmallShapes x.tail) :=
    (binaryCommonHeadValue a b m rows p.β 0).re
  have hH₁ : (∑ m ∈ S, ∑ rows ∈ binarySmallShapeSet m,
      x.binaryRealTail i j rows*H x.a x.b m rows) ≤ Q*L := by
    have h := hshort (i := i) (j := j) hK ha (ha.trans hab.le) hab₂ hba ht rfl hm₀ hl₀ hBase.1 hrows₀
      hBase.2 p.tilt_nonneg hM hMa hKM p.tilt_bound p.tilt_tail_bound p.tilt_regime
    dsimp only at h
    rw [(binaryCommonHeadValue_at_real_eq_norm (b := x.b) hK ha₂ hm₀ hrows₀ p.tilt_nonneg).1,
      Complex.ofReal_re] at h
    have he (m : Fin x.tail → ℕ) := Finset.sum_coe_sort (binarySmallShapeSet m) (fun rows ↦
      x.binaryRealTail i j rows*H x.a x.b m rows)
    simp_rw [← he]
    exact h.trans_eq (by unfold Q L; ring)
  have hH₂ : (∑ m ∈ S, ∑ rows ∈ binarySmallShapeSet m,
      x.binaryRealTail i j rows*H x.b x.a m rows) ≤ Q*L := by
    have hreg : (((x.b+x.a : ℕ) : ℝ) ≤ A₀*M ∨ b₀ ≤ p.β*M) := by
      simpa only [add_comm x.b x.a] using p.tilt_regime
    have h := hshort (i := i) (j := j) hK (ha.trans hab.le) ha hba hab₂ ht rfl hm₀ hl₀ hBase.1 hrows₀
      hBase.2 p.tilt_nonneg hM hMb hKM p.tilt_bound p.tilt_tail_bound hreg
    dsimp only at h
    rw [(binaryCommonHeadValue_at_real_eq_norm (b := x.a) hK hb₂ hm₀ hrows₀ p.tilt_nonneg).1,
      Complex.ofReal_re] at h
    have he (m : Fin x.tail → ℕ) := Finset.sum_coe_sort (binarySmallShapeSet m) (fun rows ↦
      x.binaryRealTail i j rows*H x.b x.a m rows)
    simp_rw [← he]
    refine h.trans ?_
    have hnorm := binaryCommonHeadValue_norm_swap_le hK ha₂ hab hm₀ hrows₀ hlong₀ p.tilt_nonneg
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hnorm (show 0 ≤ L by unfold L; positivity)
  calc
    _ ≤ ∑ m ∈ S, ∑ rows ∈ binarySmallShapeSet m,
        (E*(x.binaryRealTail i j rows*H x.a x.b m rows)+E*(x.binaryRealTail i j rows*H x.b x.a m rows)) := by
      refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun rows hrows ↦ ?_
      have hm' := (Finset.mem_filter.mp hm).1
      have hS := (Finset.mem_filter.mp hm).2
      have hW' := binaryLocalDisplacementWeight_short_le hK hrows hrows₀ hS hlong₀ hJ₀ hδ.le
      let U := A*(1+(i+j : ℕ))*p.U
      have hU : 0 ≤ U := mul_nonneg (mul_nonneg hA (by positivity)) p.scale_pos.le
      let Q₁ := ‖binaryCommonHeadValue x.a x.b m rows p.β 0‖
      let F₁ := ‖binaryCommonHeadValue x.b x.a m rows p.β 0‖
      have hQ₁ : Q₁ = H x.a x.b m rows := by
        unfold Q₁ H
        rw [(binaryCommonHeadValue_at_real_eq_norm (b := x.b) hK ha₂ hm' hrows p.tilt_nonneg).1,
          Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have hF₁ : F₁ = H x.b x.a m rows := by
        unfold F₁ H
        rw [(binaryCommonHeadValue_at_real_eq_norm (b := x.a) hK hb₂ hm' hrows p.tilt_nonneg).1,
          Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have hmax : max Q₁ F₁ ≤ Q₁+F₁ := max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
      have hbnd := (p.upper i j m hm' rows hrows).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hW' hU) hmax ((norm_nonneg _).trans (le_max_left _ _)) hE)
      change |x.binaryRealTerm i j m rows 0| ≤ E*(Q₁+F₁) at hbnd
      rw [hQ₁,hF₁] at hbnd
      exact (mul_le_mul_of_nonneg_left hbnd (x.binaryRealTail_nonneg i j hrows)).trans_eq (by ring)
    _ = E*((∑ m ∈ S, ∑ rows ∈ binarySmallShapeSet m, x.binaryRealTail i j rows*H x.a x.b m rows)+
        (∑ m ∈ S, ∑ rows ∈ binarySmallShapeSet m, x.binaryRealTail i j rows*H x.b x.a m rows)) := by
      simp only [Finset.sum_add_distrib,mul_add,Finset.mul_sum]
    _ ≤ E*(Q*L+Q*L) := mul_le_mul_of_nonneg_left (add_le_add hH₁ hH₂) hE
    _ = F*(c*p.U*W*Q) := by
      unfold E L F
      field_simp [hc.ne']
      ring
    _ ≤ F*x.binaryPrincipalMass := mul_le_mul_of_nonneg_left (p.lower.trans hmass) hF

end Foulkes.FixedScale
