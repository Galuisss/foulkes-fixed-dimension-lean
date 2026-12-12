import Foulkes.FixedScale.BinaryMatchedError
import Foulkes.FixedScale.BinaryScaledKernel
import Foulkes.FixedScale.BinaryZeroTilt

open scoped BigOperators

namespace Foulkes.FixedScale

def binaryCommonContent {K : ℕ} {rows : BinarySmallShapes K} (d : ℕ)
    (s : BinaryCommonCells rows) : ℕ := d-(s.1.val+1)-s.2.1.val+s.2.2.val+1

def binaryCommonHook {K : ℕ} {rows : BinarySmallShapes K} (s : BinaryCommonCells rows) : ℕ :=
  binaryHookLength (rows s.1) s.2.1 s.2.2.val

noncomputable def binaryCommonHookLog {K : ℕ} (d : ℕ) (rows : BinarySmallShapes K) (z : ℂ) : ℂ :=
  ∑ s : BinaryCommonCells rows, (binaryScaledLogKernel (binaryCommonContent d s) z -
    binaryScaledLogKernel (binaryCommonHook s) z)

noncomputable def binaryCommonHookLogConstant {K : ℕ} (d : ℕ) (rows : BinarySmallShapes K) : ℂ :=
  ∏ s : BinaryCommonCells rows, (binaryCommonContent d s : ℂ)/(binaryCommonHook s : ℂ)

noncomputable def binaryCommonHeadLog {K : ℕ} (d n : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (z : ℂ) : ℂ :=
  binaryGaussianLog d (n-∑ v, m v) z + binaryCommonHookLog d rows z

noncomputable def binaryCommonHeadLogConstant {K : ℕ} (d n : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) : ℂ :=
  binaryGaussianLogConstant d (n-∑ v, m v)*binaryCommonHookLogConstant d rows

private theorem binaryCommonContent_le {K d n i j : ℕ} {m : Fin K → ℕ}
    (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) (s : BinaryCommonCells rows) :
    binaryCommonContent d s ≤ d+n+K := by
  have hw := (Finset.mem_filter.mp hm).2
  have hl : ∑ v, m v ≤ K := (binaryWeightedCounts_ge_total m).trans (by omega)
  have hpart := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows s.1)).1
  have hrow : rows s.1 s.2.1 ≤ m s.1 := by
    rw [← hpart]
    exact Finset.single_le_sum (f := rows s.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s.2.1)
  have hv : m s.1 ≤ K := (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ s.1)).trans hl
  have hc := s.2.2.isLt
  unfold binaryCommonContent
  omega

private theorem normalizedSinh_mem_slitPlane_scaled {z : ℂ} {R t : ℝ}
    (hz : 0 ≤ z.re) (ht : 0 ≤ t) (hR : t ≤ R) (hi : R*|z.im| < 2) :
    normalizedSinh ((t : ℂ)*z/2) ∈ Complex.slitPlane := by
  have he : (t : ℂ)*z/2 = (((t/2 : ℝ) : ℂ))*z := by push_cast; ring
  rw [he]
  apply normalizedSinh_mem_slitPlane_half_strip
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    positivity
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ t/2)]
    linarith only [hi,mul_le_mul_of_nonneg_right hR (abs_nonneg z.im)]

/-- The full common character on the inner arc is the exponential
of its actual regularized logarithm times its value at zero. -/
theorem binaryCommonHeadValue_eq_exp_log {K d n i j : ℕ} (hd : 2*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β θ : ℝ} (hβ : 0 ≤ β)
    (hi : ((d+n+K : ℕ) : ℝ)*|θ| < 2) :
    binaryCommonHeadValue d n m rows β θ =
      binaryCommonHeadLogConstant d n m rows *
        Complex.exp (binaryCommonHeadLog d n m rows (binaryVerticalPoint β θ)) := by
  let z := binaryVerticalPoint β θ
  have hzr : z.re = β := by simp [z,binaryVerticalPoint,Complex.mul_re]
  have hzi : z.im = θ := by simp [z,binaryVerticalPoint,Complex.mul_im]
  have hsl {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ ((d+n+K : ℕ) : ℝ)) :
      normalizedSinh ((t : ℂ)*z/2) ≠ 0 :=
    Complex.slitPlane_ne_zero (normalizedSinh_mem_slitPlane_scaled
      (by rwa [hzr]) ht htr (by rwa [hzi]))
  have hHook (s : BinaryCommonCells rows) : binaryCommonHook s ≤ d+n+K :=
    (binaryCommonHookLength_le_twice_tail hm hrows s).trans (by omega)
  have hDen (s : BinaryCommonCells rows) : binaryComplexQuantum z (binaryCommonHook s) ≠ 0 := by
    unfold binaryComplexQuantum
    have hp : 0 < binaryCommonHook s := binaryHookLength_pos s.2.2.isLt
    rw [← Complex.ofReal_natCast (binaryCommonHook s)]
    exact mul_ne_zero (by exact_mod_cast hp.ne') (hsl (by positivity) (by exact_mod_cast hHook s))
  unfold binaryCommonHeadValue
  rw [binaryCommonGroupedHeadFactor_eq_complexHookProduct_closed hd hrows hβ hDen]
  change binaryCommonComplexHookProduct d n m rows z = _
  unfold binaryCommonComplexHookProduct binaryCommonHeadLog binaryCommonHeadLogConstant
  have hg (j : ℕ) (hj : j ∈ Finset.range (n-∑ v, m v)) : j+1 ≤ n :=
    (Finset.mem_range.mp hj).trans_le (Nat.sub_le _ _)
  rw [binaryComplexGaussianFactor_eq_exp_log (by rwa [hzr]) d _
    (fun j hj ↦ hsl (by positivity) (by exact_mod_cast (show d+j+1 ≤ d+n+K by
      have hh := hg j hj
      omega)))
    (fun j hj ↦ hsl (by positivity) (by exact_mod_cast (show j+1 ≤ d+n+K by
      have hh := hg j hj
      omega))),Complex.exp_add]
  unfold binaryCommonHookLogConstant binaryCommonHookLog
  rw [Complex.exp_sum]
  have he (s : BinaryCommonCells rows) :
      binaryComplexQuantum z (binaryCommonContent d s)/binaryComplexQuantum z (binaryCommonHook s) =
        ((binaryCommonContent d s : ℂ)/(binaryCommonHook s : ℂ))*
          Complex.exp (binaryScaledLogKernel (binaryCommonContent d s) z-
            binaryScaledLogKernel (binaryCommonHook s) z) := by
    rw [Complex.exp_sub]
    unfold binaryScaledLogKernel logNormalizedSinh
    rw [Complex.exp_log (hsl (by positivity) (by exact_mod_cast binaryCommonContent_le hm hrows s)),
      Complex.exp_log (hsl (by positivity) (by exact_mod_cast hHook s))]
    unfold binaryComplexQuantum
    rw [mul_div_mul_comm,Complex.ofReal_natCast,Complex.ofReal_natCast]
  change (binaryGaussianLogConstant _ _*Complex.exp (binaryGaussianLog _ _ z))*
    (∏ s : BinaryCommonCells rows, binaryComplexQuantum z (binaryCommonContent d s)/
      binaryComplexQuantum z (binaryCommonHook s)) = _
  simp_rw [he,Finset.prod_mul_distrib]
  change (_ : ℂ)*(_ * _) = (_ * _)*(_ * _)
  ring

/-- The full regularized logarithm has uniform second and third derivative
bounds on both binary inner-arc regimes. Each bound counts the zero and
positive colors together. -/
theorem binaryCommonHeadLog_derivatives_bounded {k : ℕ} (hk : k = 2 ∨ k = 3) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {K d n i j : ℕ},
      2*K ≤ d → K ≤ n → ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β θ R : ℝ}, 0 ≤ β → 0 < R → ((d+n+K : ℕ) : ℝ)*|θ| ≤ η →
      (((d+n+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      let z := binaryVerticalPoint β θ
      binaryCommonHeadValue d n m rows β θ =
        binaryCommonHeadLogConstant d n m rows * Complex.exp (binaryCommonHeadLog d n m rows z) ∧
      AnalyticAt ℂ (binaryCommonHeadLog d n m rows) z ∧
      ‖iteratedDeriv k (binaryCommonHeadLog d n m rows) z‖ ≤ C*n*R^k := by
  obtain ⟨η₀,C,hη,hC,hK⟩ := binaryScaledLogKernel_derivatives_bounded
  let η := min η₀ 1
  refine ⟨η,2*C,lt_min hη (by norm_num),by positivity,?_⟩
  intro K d n i j hd hn m hm rows hrows β θ R hβ hR hi hR' z
  let N : ℝ := ((d+n+K : ℕ) : ℝ)
  let q : ℕ := n-∑ v, m v
  have hzr : z.re = β := by simp [z,binaryVerticalPoint,Complex.mul_re]
  have hzi : z.im = θ := by simp [z,binaryVerticalPoint,Complex.mul_im]
  refine ⟨binaryCommonHeadValue_eq_exp_log hd hm hrows hβ
    ((hi.trans (min_le_right _ _)).trans_lt (by norm_num)),?_⟩
  have hcell {t : ℝ} (ht : 0 ≤ t) (hN : t ≤ N) :
      AnalyticAt ℂ (binaryScaledLogKernel t) z ∧
      ‖iteratedDeriv k (binaryScaledLogKernel t) z‖ ≤ C*R^k := by
    have htθ : t*|z.im| ≤ η₀ := by
      rw [hzi]
      exact (mul_le_mul_of_nonneg_right hN (abs_nonneg θ)).trans
        (hi.trans (min_le_left _ _))
    have hor : t ≤ R ∨ 1 ≤ R*z.re := by
      rw [hzr]
      exact hR'.imp (hN.trans ·) id
    have h := hK ht hR (by rwa [hzr]) htθ hor
    refine ⟨h.1,?_⟩
    rcases hk with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  have hsum {ι : Type} (S : Finset ι) (U W : ι → ℝ)
      (hU : ∀ j ∈ S, 0 ≤ U j ∧ U j ≤ N) (hW : ∀ j ∈ S, 0 ≤ W j ∧ W j ≤ N) :
      AnalyticAt ℂ (fun v ↦ ∑ j ∈ S, (binaryScaledLogKernel (U j) v-binaryScaledLogKernel (W j) v)) z ∧
      ‖iteratedDeriv k (fun v ↦ ∑ j ∈ S,
        (binaryScaledLogKernel (U j) v-binaryScaledLogKernel (W j) v)) z‖ ≤ S.card*(2*(C*R^k)) := by
    have hA (j : ι) (hj : j ∈ S) : AnalyticAt ℂ
        (fun v ↦ binaryScaledLogKernel (U j) v-binaryScaledLogKernel (W j) v) z :=
      (hcell (hU j hj).1 (hU j hj).2).1.sub (hcell (hW j hj).1 (hW j hj).2).1
    refine ⟨Finset.analyticAt_fun_sum _ hA,?_⟩
    rw [iteratedDeriv_fun_sum (fun j hj ↦ (hA j hj).contDiffAt)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, 2*(C*R^k) := by
        apply Finset.sum_le_sum
        intro j hj
        have hU' := hcell (hU j hj).1 (hU j hj).2
        have hW' := hcell (hW j hj).1 (hW j hj).2
        rw [iteratedDeriv_fun_sub hU'.1.contDiffAt hW'.1.contDiffAt]
        exact (norm_sub_le _ _).trans ((add_le_add hU'.2 hW'.2).trans_eq (by ring))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hg (j : ℕ) (hj : j ∈ Finset.range q) : j+1 ≤ n :=
    (Finset.mem_range.mp hj).trans_le (Nat.sub_le _ _)
  have hG := hsum (Finset.range q) (fun j : ℕ ↦ (d : ℝ)+j+1) (fun j : ℕ ↦ (j : ℝ)+1)
    (fun j hj ↦ ⟨by positivity,by dsimp only [N]; exact_mod_cast (show d+j+1 ≤ d+n+K by
      have hh := hg j hj
      omega)⟩)
    (fun j hj ↦ ⟨by positivity,by dsimp only [N]; exact_mod_cast (show j+1 ≤ d+n+K by
      have hh := hg j hj
      omega)⟩)
  have hS := hsum Finset.univ (fun s : BinaryCommonCells rows ↦ (binaryCommonContent d s : ℝ))
    (fun s ↦ (binaryCommonHook s : ℝ))
    (fun s _ ↦ ⟨by positivity,by dsimp only [N]; exact_mod_cast binaryCommonContent_le hm hrows s⟩)
    (fun s _ ↦ ⟨by positivity,by dsimp only [N]; exact_mod_cast
      (show binaryCommonHook s ≤ d+n+K from
        (binaryCommonHookLength_le_twice_tail hm hrows s).trans (by omega))⟩)
  have hA₁ : AnalyticAt ℂ (binaryGaussianLog d q) z := hG.1
  have hA₂ : AnalyticAt ℂ (binaryCommonHookLog d rows) z := hS.1
  unfold binaryCommonHeadLog
  refine ⟨hA₁.add hA₂,?_⟩
  change ‖iteratedDeriv k (fun v ↦ binaryGaussianLog d q v+binaryCommonHookLog d rows v) z‖ ≤ _
  rw [iteratedDeriv_fun_add hA₁.contDiffAt hA₂.contDiffAt]
  have hw := (Finset.mem_filter.mp hm).2
  have hl : ∑ v, m v ≤ n := ((binaryWeightedCounts_ge_total m).trans
    (show binaryWeightedCounts m ≤ K by omega)).trans hn
  calc
    _ ≤ (((Finset.range q).card : ℝ)*(2*(C*R^k)))+
        (((Finset.univ : Finset (BinaryCommonCells rows)).card : ℝ)*(2*(C*R^k))) :=
      (norm_add_le _ _).trans (add_le_add hG.2 hS.2)
    _ = _ := by
      rw [Finset.card_range,Finset.card_univ,Fintype.card_congr (binaryCommonRowMajor hrows),Fintype.card_fin]
      have he : (q : ℝ)+(↑(∑ v, m v : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hl
      nlinarith only [congrArg (fun x : ℝ ↦ x*(2*(C*R^k))) he]

/-- The third-derivative estimate in the notation of binary localization. -/
theorem binaryCommonHeadLog_bounded_third :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {K d n i j : ℕ},
      2*K ≤ d → K ≤ n → ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β θ R : ℝ}, 0 ≤ β → 0 < R → ((d+n+K : ℕ) : ℝ)*|θ| ≤ η →
      (((d+n+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      let z := binaryVerticalPoint β θ
      binaryCommonHeadValue d n m rows β θ =
        binaryCommonHeadLogConstant d n m rows * Complex.exp (binaryCommonHeadLog d n m rows z) ∧
      AnalyticAt ℂ (binaryCommonHeadLog d n m rows) z ∧
      ‖iteratedDeriv 3 (binaryCommonHeadLog d n m rows) z‖ ≤ C*n*R^3 :=
  binaryCommonHeadLog_derivatives_bounded (Or.inr rfl)

end Foulkes.FixedScale
