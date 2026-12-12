import Foulkes.FixedScale.BinaryHeadLog

open Set

namespace Foulkes.FixedScale

private theorem norm_le_of_zero_of_derivative_bound {F D : ℝ → ℂ} {C : ℝ}
    (h₀ : F 0 = 0) (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (D t) t)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖F t‖ ≤ C*t := by
  have hcon (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1,hs.2.trans ht.2⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hD s (hcon s hs)).hasDerivWithinAt) (fun s hs ↦ hC s (hcon s hs))
    (convex_Icc (0 : ℝ) t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simpa only [h₀,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using h

private theorem HasDerivAt_affine_complex_comp {L : ℂ → ℂ} {w c : ℂ} {s : ℝ}
    (hL : DifferentiableAt ℂ L (w+c*(s : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ L (w+c*(t : ℂ))) (c*deriv L (w+c*(s : ℂ))) s := by
  have hlin : HasDerivAt (fun t : ℂ ↦ w+c*t) c (s : ℂ) := by
    simpa only [id_eq,mul_one] using
      (((hasDerivAt_id (s : ℂ)).const_mul c).const_add w)
  have hd := (hL.hasDerivAt.comp (s : ℂ) hlin).comp_ofReal
  simpa only [Function.comp_def,mul_comm c (deriv L (w+c*(s : ℂ)))] using hd

/-- Taylor's quadratic approximation along a complex segment with a
real parameter, using a uniform bound on the third complex derivative. -/
theorem binaryComplexSegment_quadratic_error {L : ℂ → ℂ} {w c : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ L (w+c*(t : ℂ)))
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 3 L (w+c*(t : ℂ))‖ ≤ C) :
    ‖L (w+c)-L w-c*deriv L w-c^2*iteratedDeriv 2 L w/2‖ ≤ C*‖c‖^3 := by
  let P (t : ℝ) := w+c*(t : ℂ)
  let A := deriv L w
  let B := deriv (deriv L) w
  let F₀ (t : ℝ) := L (P t)-L w-c*(t : ℂ)*A-c^2*(t : ℂ)^2*B/2
  let F₁ (t : ℝ) := c*(deriv L (P t)-A)-c^2*(t : ℂ)*B
  let F₂ (t : ℝ) := c^2*(deriv (deriv L) (P t)-B)
  let F₃ (t : ℝ) := c^3*iteratedDeriv 3 L (P t)
  have h₀ : F₀ 0 = 0 := by simp [F₀,P]
  have h₁ : F₁ 0 = 0 := by simp [F₁,P,A]
  have h₂ : F₂ 0 = 0 := by simp [F₂,P,B]
  have hF₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F₀ (F₁ t) t := by
    have h := HasDerivAt_affine_complex_comp (hL t ht).differentiableAt
    have hl := (((hasDerivAt_id t).ofReal_comp).const_mul c).mul_const A
    have hq := (((((hasDerivAt_id t).ofReal_comp).pow 2).const_mul (c^2)).mul_const B).div_const 2
    have he := ((h.sub_const (L w)).sub hl).sub hq
    convert he using 1
    · rfl
    · dsimp [P,F₁,A,B]
      simp only [mul_one,pow_one]
      ring
  have hF₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F₁ (F₂ t) t := by
    have h := HasDerivAt_affine_complex_comp (hL t ht).deriv.differentiableAt
    have hl := (((hasDerivAt_id t).ofReal_comp).const_mul (c^2)).mul_const B
    have he := ((h.sub_const A).const_mul c).sub hl
    convert he using 1
    · rfl
    · simp only [P,F₂,Complex.ofReal_one,mul_one]
      ring
  have hF₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F₂ (F₃ t) t := by
    have h := HasDerivAt_affine_complex_comp (hL t ht).deriv.deriv.differentiableAt
    have he := (h.sub_const B).const_mul (c^2)
    convert he using 1
    simp only [P,F₃,iteratedDeriv_succ,iteratedDeriv_zero]
    ring
  let D := C*‖c‖^3
  have hD₀ : 0 ≤ D := by unfold D; positivity
  have hb₃ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖F₃ t‖ ≤ D := by
    unfold F₃ D
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left (hD t ht) (by positivity)).trans_eq (mul_comm _ _)
  have hb₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖F₂ t‖ ≤ D :=
    (norm_le_of_zero_of_derivative_bound h₂ hF₂ hb₃ ht).trans (mul_le_of_le_one_right hD₀ ht.2)
  have hb₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖F₁ t‖ ≤ D :=
    (norm_le_of_zero_of_derivative_bound h₁ hF₁ hb₂ ht).trans (mul_le_of_le_one_right hD₀ ht.2)
  have hb₀ := norm_le_of_zero_of_derivative_bound h₀ hF₀ hb₁ (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
  simpa only [D,F₀,P,A,B,Complex.ofReal_one,mul_one,one_pow,iteratedDeriv_succ,iteratedDeriv_zero] using hb₀

/-- The true binary character's regular logarithm has the uniform
quadratic expansion needed on the inner contour. -/
theorem binaryCommonHeadLog_vertical_quadratic_error :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {K d n i j : ℕ}, 2*K ≤ d → K ≤ n →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β θ R : ℝ}, 0 ≤ β → 0 < R → ((d+n+K : ℕ) : ℝ)*|θ| ≤ η →
      (((d+n+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      let L := binaryCommonHeadLog d n m rows
      let c := (θ : ℂ)*Complex.I
      ‖L (binaryVerticalPoint β θ)-L (β : ℂ)-c*deriv L (β : ℂ)-
        c^2*iteratedDeriv 2 L (β : ℂ)/2‖ ≤ C*n*R^3*|θ|^3 := by
  obtain ⟨η,C,hη,hC,h⟩ := binaryCommonHeadLog_bounded_third
  refine ⟨η,C,hη,hC,?_⟩
  intro K d n i j hd hn m hm rows hrows β θ R hβ hR hi hor L c
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((d+n+K : ℕ) : ℝ)*|θ*t| ≤ η := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg θ) ht.2) (by positivity)).trans hi
  have he (t : ℝ) : (β : ℂ)+c*(t : ℂ) = binaryVerticalPoint β (θ*t) := by
    dsimp [c,binaryVerticalPoint]
    push_cast
    ring
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticAt ℂ L ((β : ℂ)+c*(t : ℂ)) := by
    rw [he]
    exact (h hd hn hm hrows hβ hR (hs t ht) hor).2.1
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDeriv 3 L ((β : ℂ)+c*(t : ℂ))‖ ≤ C*n*R^3 := by
    rw [he]
    exact (h hd hn hm hrows hβ hR (hs t ht) hor).2.2
  have ht := binaryComplexSegment_quadratic_error (by positivity : 0 ≤ C*(n : ℝ)*R^3) ha hb
  simpa only [show (β : ℂ)+c = binaryVerticalPoint β θ from rfl,c,norm_mul,Complex.norm_I,
    mul_one,Complex.norm_real,Real.norm_eq_abs] using ht

end Foulkes.FixedScale
