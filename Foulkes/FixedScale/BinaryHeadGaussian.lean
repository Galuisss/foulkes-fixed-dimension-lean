import Foulkes.FixedScale.BinaryVerticalTaylor

open Set
open scoped BigOperators

namespace Foulkes.FixedScale

private theorem deriv_im_eq_of_real_axis {f : ℂ → ℂ} {b : ℝ}
    (hf : DifferentiableAt ℂ f (b : ℂ)) (hreal : ∀ t, b ≤ t → (f (t : ℂ)).im = 0) :
    (deriv f (b : ℂ)).im = 0 := by
  have h := (hf.hasDerivAt.const_mul (-Complex.I)).real_of_complex
  have hd : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) (deriv f (b : ℂ)).im b := by
    simpa only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg] using h
  have h₀ : HasDerivWithinAt (fun t : ℝ ↦ (f (t : ℂ)).im) 0 (Ici b) b :=
    (hasDerivAt_const b (0 : ℝ)).hasDerivWithinAt.congr_of_mem
      (fun t ht ↦ hreal t ht) self_mem_Ici
  exact (uniqueDiffWithinAt_Ici b).eq_deriv _ hd.hasDerivWithinAt h₀

private theorem binaryScaledLogKernel_im_ofReal {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 ≤ β) :
    (binaryScaledLogKernel t (β : ℂ)).im = 0 := by
  have he : (t : ℂ)*(β : ℂ)/2 = ((t*β/2 : ℝ) : ℂ) := by push_cast; rfl
  unfold binaryScaledLogKernel logNormalizedSinh
  rw [he,normalizedSinh_ofReal,← Complex.ofReal_log (realNormalizedSinh_pos (by positivity)).le,
    Complex.ofReal_im]

theorem binaryCommonHeadLog_im_ofReal {K d n : ℕ} (m : Fin K → ℕ) (rows : BinarySmallShapes K)
    {β : ℝ} (hβ : 0 ≤ β) : (binaryCommonHeadLog d n m rows (β : ℂ)).im = 0 := by
  unfold binaryCommonHeadLog binaryCommonHookLog binaryGaussianLog
  rw [Complex.add_im,Complex.im_sum,Complex.im_sum]
  have hA (j : ℕ) : (logNormalizedSinh ((((d : ℝ)+j+1 : ℝ) : ℂ)*(β : ℂ)/2) -
      logNormalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*(β : ℂ)/2)).im = 0 := by
    rw [Complex.sub_im]
    exact sub_eq_zero.2 ((binaryScaledLogKernel_im_ofReal (by positivity : 0 ≤ (d : ℝ)+j+1) hβ).trans
      (binaryScaledLogKernel_im_ofReal (by positivity : 0 ≤ (j : ℝ)+1) hβ).symm)
  have hB (s : BinaryCommonCells rows) :
      (binaryScaledLogKernel (binaryCommonContent d s) (β : ℂ) -
        binaryScaledLogKernel (binaryCommonHook s) (β : ℂ)).im = 0 := by
    rw [Complex.sub_im,binaryScaledLogKernel_im_ofReal (by positivity) hβ,
      binaryScaledLogKernel_im_ofReal (by positivity) hβ,sub_zero]
  simp only [hA,hB,Finset.sum_const_zero,add_zero]

theorem binaryCommonHeadLog_real_derivatives {K d n i j : ℕ} (hd : 2*K ≤ d) (hn : K ≤ n)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 ≤ β) :
    (deriv (binaryCommonHeadLog d n m rows) (β : ℂ)).im = 0 ∧
      (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) (β : ℂ)).im = 0 := by
  obtain ⟨η,C,hη,_hC,h⟩ := binaryCommonHeadLog_bounded_third
  let L := binaryCommonHeadLog d n m rows
  have hA (t : ℝ) (ht : 0 ≤ t) : AnalyticAt ℂ L (t : ℂ) := by
    have hE := h hd hn hm hrows (β := t) (θ := 0) (R := ((d+n+K : ℕ) : ℝ)+1) ht
      (by positivity) (by simpa only [abs_zero,mul_zero] using hη.le)
      (Or.inl (by linarith))
    simpa only [binaryVerticalPoint,Complex.ofReal_zero,zero_mul,add_zero] using hE.2.1
  have hD (t : ℝ) (ht : 0 ≤ t) : (deriv L (t : ℂ)).im = 0 :=
    deriv_im_eq_of_real_axis (hA t ht).differentiableAt
      (fun _ hx ↦ binaryCommonHeadLog_im_ofReal m rows (ht.trans hx))
  exact ⟨hD β hβ,by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact deriv_im_eq_of_real_axis (hA β hβ).deriv.differentiableAt (fun t ht ↦ hD t (hβ.trans ht))⟩

/-- The actual common head value is relatively close to its centered
Gaussian model throughout the binary inner arc. -/
theorem binaryCommonHeadValue_gaussian_error :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {K d n i j : ℕ}, 2*K ≤ d → K ≤ n →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β θ R : ℝ}, 0 ≤ β → 0 < R → ((d+n+K : ℕ) : ℝ)*|θ| ≤ η →
      (((d+n+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      let L := binaryCommonHeadLog d n m rows
      let μ := (deriv L (β : ℂ)).re
      let V := (iteratedDeriv 2 L (β : ℂ)).re
      let ε := C*(n : ℝ)*R^3*|θ|^3
      let G := Complex.exp (((θ*μ : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))
      ‖binaryCommonHeadValue d n m rows β θ-binaryCommonHeadValue d n m rows β 0*G‖ ≤
        ‖binaryCommonHeadValue d n m rows β 0‖*Real.exp (-(θ^2*V/2))*ε*Real.exp ε := by
  obtain ⟨η₀,C,hη,hC,hTaylor⟩ := binaryCommonHeadLog_vertical_quadratic_error
  let η := min η₀ 1
  refine ⟨η,C,lt_min hη (by norm_num),hC,?_⟩
  intro K d n i j hd hn m hm rows hrows β θ R hβ hR hi hor L μ V ε G
  let Q (t : ℝ) := binaryCommonHeadValue d n m rows β t
  let c := (θ : ℂ)*Complex.I
  let E := L (binaryVerticalPoint β θ)-L (β : ℂ)-c*deriv L (β : ℂ)-c^2*iteratedDeriv 2 L (β : ℂ)/2
  have hE : ‖E‖ ≤ ε := hTaylor hd hn hm hrows hβ hR (hi.trans (min_le_left _ _)) hor
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  obtain ⟨h₁,h₂⟩ := binaryCommonHeadLog_real_derivatives hd hn hm hrows hβ
  have hμ : deriv L (β : ℂ) = (μ : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using h₁)
  have hV : iteratedDeriv 2 L (β : ℂ) = (V : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using h₂)
  have hL : L (binaryVerticalPoint β θ) =
      L (β : ℂ)+((((θ*μ : ℝ) : ℂ)*Complex.I)-((θ^2*V/2 : ℝ) : ℂ))+E := by
    have hI : Complex.I^2 = -1 := Complex.I_sq
    dsimp [E]
    rw [hμ,hV]
    simp only [c,mul_pow,hI]
    push_cast
    ring
  have hQθ := binaryCommonHeadValue_eq_exp_log hd hm hrows hβ
    ((hi.trans (min_le_right _ _)).trans_lt (by norm_num : (1 : ℝ) < 2))
  have hQ₀ := binaryCommonHeadValue_eq_exp_log hd hm hrows (n := n) (θ := 0) hβ (by simp)
  change Q θ = binaryCommonHeadLogConstant d n m rows*Complex.exp (L (binaryVerticalPoint β θ)) at hQθ
  change Q 0 = binaryCommonHeadLogConstant d n m rows*Complex.exp (L (binaryVerticalPoint β 0)) at hQ₀
  rw [show binaryVerticalPoint β 0 = (β : ℂ) by simp [binaryVerticalPoint]] at hQ₀
  have hQ : Q θ = Q 0*G*Complex.exp E := by
    rw [hQθ,hL,Complex.exp_add,Complex.exp_add,hQ₀]
    dsimp [G]
    ring
  have hGn : ‖G‖ = Real.exp (-(θ^2*V/2)) := by
    change ‖Complex.exp (((θ*μ : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))‖ = _
    rw [Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re]
    ring
  change ‖Q θ-Q 0*G‖ ≤ _
  rw [hQ,← mul_sub_one,norm_mul,norm_mul,hGn]
  have hExp : ‖Complex.exp E-1‖ ≤ ‖E‖*Real.exp ‖E‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp E 1
  have hExp' : ‖Complex.exp E-1‖ ≤ ε*Real.exp ε :=
    hExp.trans (mul_le_mul hE (Real.exp_le_exp.mpr hE) (Real.exp_pos _).le hε)
  exact (mul_le_mul_of_nonneg_left hExp' (by positivity)).trans_eq (by ring)

/-- The actual head on the inner arc is bounded by a constant times
its real value multiplied by the Gaussian envelope. -/
theorem binaryCommonHeadValue_gaussian_majorant :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {K d n i j : ℕ}, 2*K ≤ d → K ≤ n →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β θ R : ℝ}, 0 ≤ β → 0 < R → ((d+n+K : ℕ) : ℝ)*|θ| ≤ η →
      (((d+n+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) → C*(n : ℝ)*R^3*|θ|^3 ≤ 1 →
      let V := (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) (β : ℂ)).re
      ‖binaryCommonHeadValue d n m rows β θ‖ ≤
        (1+Real.exp 1)*‖binaryCommonHeadValue d n m rows β 0‖*Real.exp (-(θ^2*V/2)) := by
  obtain ⟨η,C,hη,hC,h⟩ := binaryCommonHeadValue_gaussian_error
  refine ⟨η,C,hη,hC,?_⟩
  intro K d n i j hd hn m hm rows hrows β θ R hβ hR hi hor hsmall V
  let L := binaryCommonHeadLog d n m rows
  let μ := (deriv L (β : ℂ)).re
  let G := Complex.exp (((θ*μ : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))
  let e := C*(n : ℝ)*R^3*|θ|^3
  let Q (t : ℝ) := binaryCommonHeadValue d n m rows β t
  have hG : ‖G‖ = Real.exp (-(θ^2*V/2)) := by
    change ‖Complex.exp (((θ*μ : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))‖ = _
    rw [Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re]
    simp
  have hE : ‖Q θ-Q 0*G‖ ≤ ‖Q 0‖*Real.exp (-(θ^2*V/2))*e*Real.exp e :=
    h hd hn hm hrows hβ hR hi hor
  have hE' : e*Real.exp e ≤ Real.exp 1 :=
    (mul_le_mul hsmall (Real.exp_le_exp.mpr hsmall) (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
  have hSum := norm_add_le (Q θ-Q 0*G) (Q 0*G)
  rw [sub_add_cancel,norm_mul,hG] at hSum
  calc
    _ ≤ (‖Q 0‖*Real.exp (-(θ^2*V/2))*e*Real.exp e)+(‖Q 0‖*Real.exp (-(θ^2*V/2))) :=
      hSum.trans (add_le_add hE le_rfl)
    _ = (1+e*Real.exp e)*‖Q 0‖*Real.exp (-(θ^2*V/2)) := by ring
    _ ≤ _ := by gcongr

end Foulkes.FixedScale
