import Foulkes.Transition.EmptyTails.Tilt

namespace Foulkes.FixedScale.Transition

open Finset Real CountCurve Set Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- The endpoint truncation, in the normalization of the empty-count proof. -/
def emptyCountCutoff (a : ℕ) (δ : ℝ) : ℕ :=
  ⌊(1-δ)*(a:ℝ)⌋₊

/-- The part of the actual count sum on which the axis factor is expanded. -/
def emptyCountWindow (a : ℕ) (δ ε s : ℝ) : Finset ℕ :=
  (range (emptyCountCutoff a δ+1)).filter (fun j => |(j:ℝ)-s| ≤ (a:ℝ)^(1/2+2*ε))

private theorem window_radius_le {a : ℕ} {δ ε s : ℝ}
    (hs : s ≤ (1-2*δ)*(a:ℝ)) (hwidth : (a:ℝ)^(1/2+2*ε) ≤ δ*a)
    {j : ℕ} (hj : j ∉ emptyCountWindow a δ ε s) : (a:ℝ)^(1/2+2*ε) ≤ |(j:ℝ)-s| := by
  by_contra! h
  apply hj
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),h.le⟩
  have hj' := le_abs_self ((j:ℝ)-s)
  linarith only [hs,hwidth,h,hj']

/-- The retained window has a uniform polynomial absolute cost. -/
theorem sum_norm_emptyCountWindow_le {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) {ξ δ ε s : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : x.b ≤ 2*x.a^2) (hε : 0 < ε) (hp : emptyCountPole x u ξ ((x.a:ℝ)^(-ε/2))) :
    (∑ j ∈ emptyCountWindow x.a δ ε s,
      (‖emptyCountColorTerm x t u ξ j‖+‖emptyCountColorDerivativeTerm x t u ξ j‖)) ≤
      (x.a:ℝ)^((4*(r+3)+4:ℕ)+ε/2)*exp (mixedColorPressure x t (fun k => ‖u k‖) ξ) := by
  have hp' : (x.a:ℝ)^(-ε/2)/2 ≤ (x.a:ℝ)^(-ε/2) := by
    have h : 0 ≤ (x.a:ℝ)^(-ε/2) := by positivity
    linarith only [h]
  obtain ⟨hs, hbnd⟩ := emptyCount_absoluteSum_le x t u ht hb hε hp' hp
  exact (hs.sum_le_tsum _ (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hbnd

private theorem power_mul_exp_le {d τ : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (m : ℕ) :
    d^m ≤ ((m.factorial:ℝ)/(τ/2)^m)*exp (τ*d/2) := by
  have H := pow_div_factorial_le_exp (τ*d/2) (by positivity) m
  have hh : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hh' : 0 < (τ/2)^m := by positivity
  have H' := (div_le_iff₀ hh).mp H
  rw [show τ*d/2 = (τ/2)*d by ring,mul_pow] at H'
  calc
    _ ≤ exp ((τ/2)*d)*(m.factorial:ℝ)/(τ/2)^m :=
      (le_div_iff₀ hh').2 (by rwa [mul_comm (d^m)])
    _ = _ := by rw [show (τ/2)*d = τ*d/2 by ring]; ring

private theorem centeredMoment_tilt_le {f : ℝ → ℕ → ℝ} (hf : ∀ ξ j, 0 ≤ f ξ j)
    (hshift : ∀ ξ τ j, f ξ j = exp (-τ*j)*f (ξ+τ) j)
    (ξ τ s R : ℝ) (hτ : 0 < τ) (m j : ℕ) (hR : R ≤ |(j:ℝ)-s|) :
    |(j:ℝ)-s|^m*f ξ j ≤
      ((m.factorial:ℝ)/(τ/2)^m)*exp (-τ*R/2)*
        (exp (-τ*s)*f (ξ+τ) j + exp (τ*s)*f (ξ-τ) j) := by
  let P := (m.factorial:ℝ)/(τ/2)^m
  have hP : 0 ≤ P := by positivity
  have h := mul_le_mul_of_nonneg_right (power_mul_exp_le (abs_nonneg ((j:ℝ)-s)) hτ m) (hf ξ j)
  have hE : exp (-τ*|(j:ℝ)-s|/2) ≤ exp (-τ*R/2) :=
    exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hR hτ.le])
  change _ ≤ P*exp (-τ*R/2)*_
  rcases le_total s (j:ℝ) with hj | hj
  · refine h.trans ?_
    calc
      _ = P*exp (-τ*|(j:ℝ)-s|/2)*(exp (-τ*s)*f (ξ+τ) j) := by
        rw [hshift ξ τ j,abs_of_nonneg (sub_nonneg.mpr hj)]
        let d := (j:ℝ)-s
        change P*exp (τ*d/2)*(exp (-τ*j)*f (ξ+τ) j) = _
        have he : exp (τ*d/2)*exp (-τ*j) = exp (-τ*d/2)*exp (-τ*s) := by
          rw [← exp_add,← exp_add]
          congr 1
          unfold d
          ring
        rw [← mul_assoc, mul_assoc P, he]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hE hP)
        (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (hf _ _)))
        (mul_nonneg (exp_pos _).le (hf _ _)) (by positivity)
  · refine h.trans ?_
    calc
      _ = P*exp (-τ*|(j:ℝ)-s|/2)*(exp (τ*s)*f (ξ-τ) j) := by
        rw [hshift ξ (-τ) j,← sub_eq_add_neg,abs_of_nonpos (sub_nonpos.mpr hj),neg_neg]
        let d := -((j:ℝ)-s)
        change P*exp (τ*d/2)*(exp (τ*j)*f (ξ-τ) j) = _
        have he : exp (τ*d/2)*exp (τ*j) = exp (-τ*d/2)*exp (τ*s) := by
          rw [← exp_add,← exp_add]
          congr 1
          unfold d
          ring
        rw [← mul_assoc,mul_assoc P,he]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hE hP)
        (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (hf _ _)))
        (mul_nonneg (exp_pos _).le (hf _ _)) (by positivity)

private theorem centeredMoment_tilt_tsum_le {ι : Type*} (ιj : ι ↪ ℕ)
    {f : ℝ → ℕ → ℝ} (hf : ∀ ξ j, 0 ≤ f ξ j)
    (hshift : ∀ ξ τ j, f ξ j = exp (-τ*j)*f (ξ+τ) j)
    {ξ τ s R : ℝ} (hτ : 0 < τ) (m : ℕ) (hR : ∀ i, R ≤ |(ιj i:ℝ)-s|)
    (hp : Summable (f (ξ+τ))) (hn : Summable (f (ξ-τ))) :
    (Summable fun i => |(ιj i:ℝ)-s|^m*f ξ (ιj i)) ∧
    (∑' i, |(ιj i:ℝ)-s|^m*f ξ (ιj i)) ≤ ((m.factorial:ℝ)/(τ/2)^m)*exp (-τ*R/2)*
      (exp (-τ*s)*(∑' j, f (ξ+τ) j) + exp (τ*s)*(∑' j, f (ξ-τ) j)) := by
  let D := ((m.factorial:ℝ)/(τ/2)^m)*exp (-τ*R/2)
  let g (j : ℕ) := D*(exp (-τ*s)*f (ξ+τ) j + exp (τ*s)*f (ξ-τ) j)
  have hg : Summable g := ((hp.mul_left _).add (hn.mul_left _)).mul_left _
  have hdom (i : ι) := centeredMoment_tilt_le hf hshift ξ τ s R hτ m (ιj i) (hR i)
  have hs := (hg.comp_injective ιj.injective).of_nonneg_of_le
    (f:=g ∘ ιj) (g:=fun i => |(ιj i:ℝ)-s|^m*f ξ (ιj i))
    (fun i => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hf _ _)) hdom
  refine ⟨hs,?_⟩
  have htsum := hs.tsum_le_tsum_of_inj ιj ιj.injective
    (fun j _ => show 0 ≤ g j from mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (exp_pos _).le (hf _ _)) (mul_nonneg (exp_pos _).le (hf _ _))))
    hdom hg
  dsimp only [g] at htsum
  rw [((hp.mul_left _).add (hn.mul_left _)).tsum_mul_left,
    (hp.mul_left _).tsum_add (hn.mul_left _),hp.tsum_mul_left,hn.tsum_mul_left] at htsum
  exact htsum

private theorem eventually_window_radius_le {δ ε : ℝ} (hδ : 0 < δ) (hε' : ε < 1/16) :
    ∀ᶠ a : ℝ in atTop, a^(1/2+2*ε) ≤ δ*a := by
  have h := tendsto_rpow_neg_atTop (by linarith only [hε'] : 0 < 1/2-2*ε)
  filter_upwards [eventually_ge_atTop (1:ℝ),h.eventually (gt_mem_nhds hδ)] with a ha ha'
  have ha₀ : 0 < a := by linarith only [ha]
  have he : a^(1/2+2*ε) = a^(-(1/2-2*ε))*a := by
    conv_rhs => arg 2; rw [← rpow_one a]
    rw [← rpow_add ha₀]
    congr 1
    ring
  exact he.le.trans (mul_le_mul_of_nonneg_right ha'.le ha₀.le)

private theorem eventually_window_tail_factor {ε : ℝ} (hε : 0 < ε) (D N : ℝ) (m : ℕ) :
    ∀ᶠ a : ℝ in atTop,
      ((m.factorial:ℝ)/(a^(-1/2-ε)/2)^m)*a^D*2*exp (-a^ε/4) ≤ a^(-N) := by
  let p := D+(1/2+ε)*(m:ℝ)+N
  let C := 2*(m.factorial:ℝ)*2^m
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/ε) (1/4) (by norm_num)).comp
    (tendsto_rpow_atTop hε)
  have h' := h.const_mul C
  simp only [mul_zero,Function.comp_def] at h'
  filter_upwards [eventually_ge_atTop (1:ℝ),
    h'.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with a ha hs
  have ha₀ : 0 < a := by linarith only [ha]
  rw [← rpow_mul ha₀.le,show ε*(p/ε) = p by field_simp [hε.ne']] at hs
  have hnorm : ((m.factorial:ℝ)/(a^(-1/2-ε)/2)^m)*a^D*2*exp (-a^ε/4)*a^N =
      C*(a^p*exp (-(1/4)*a^ε)) := by
    rw [div_pow,div_div_eq_mul_div,div_eq_mul_inv,← rpow_natCast (a^(-1/2-ε)) m,
      ← rpow_mul ha₀.le,← rpow_neg ha₀.le]
    have hsum : a^p = a^(-((-1/2-ε)*(m:ℝ)))*a^D*a^N := by
      rw [← rpow_add ha₀,← rpow_add ha₀]
      congr 1
      unfold p
      ring
    rw [hsum,show -a^ε/4 = -(1/4)*a^ε by ring]
    unfold C
    ring
  rw [rpow_neg ha₀.le,← one_div,le_div_iff₀ (rpow_pos_of_pos ha₀ _),hnorm]
  exact hs.le

/-- Away from the retained window, every fixed weighted absolute moment
is smaller than any power of the size relative to the real pressure.
The full weighted series are absolutely summable. -/
theorem emptyCount_centeredMoment_tail (r : ℕ) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (hε' : ε < 1/16) (N : ℝ) (m : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ (x : Configuration r) (t : ℝ) (u : Fin (r+2) → ℂ) (ξ s : ℝ),
      (x.a:ℝ) = a → x.b ≤ 2*x.a^2 → t ∈ Icc (0:ℝ) 1 → s ≤ (1-2*δ)*a →
      interpolatedCountMean x.a x.b (fun k => ‖u k‖) t ξ = s →
      emptyCountPole x u ξ (a^(-ε/2)) →
      let T := emptyCountWindow x.a δ ε s
      let c := emptyCountColorTerm x t u ξ
      let d := emptyCountColorDerivativeTerm x t u ξ
      let K := mixedColorPressure x t (fun k => ‖u k‖) ξ
      (Summable (fun j : ℕ => ‖((j:ℂ)-s)^m*c j‖) ∧ Summable (fun j : ℕ => ‖((j:ℂ)-s)^m*d j‖)) ∧
      (∑' j : {j // j ∉ T}, (‖((j.val:ℂ)-s)^m*c j.val‖+‖((j.val:ℂ)-s)^m*d j.val‖)) ≤ a^(-N)*exp K := by
  let D : ℝ := (4*(r+3)+4:ℕ)+ε/2
  filter_upwards [eventually_emptyCountTilt_bounds hε,eventually_window_radius_le hδ hε',
    eventually_window_tail_factor hε D N m] with a ha hwidth hfactor
  intro x t u ξ s hx hb ht hs hstat hp
  dsimp only
  let T := emptyCountWindow x.a δ ε s
  let R := a^(1/2+2*ε)
  let τ := a^(-1/2-ε)
  let γ := a^(-ε/2)
  let K := mixedColorPressure x t (fun k => ‖u k‖) ξ
  let f (ζ : ℝ) (j : ℕ) := ‖emptyCountColorTerm x t u ζ j‖+‖emptyCountColorDerivativeTerm x t u ζ j‖
  have ha₀ : 0 < a := by have := ha.1; linarith
  have hτ : 0 < τ := rpow_pos_of_pos ha₀ _
  have hγ : 0 < γ := rpow_pos_of_pos ha₀ _
  have hf (ζ : ℝ) (j : ℕ) : 0 ≤ f ζ j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hshift (ζ σ : ℝ) (j : ℕ) : f ζ j = exp (-σ*j)*f (ζ+σ) j := by
    unfold f
    conv_lhs =>
      rw [emptyCountColorTerm_shift x t u ζ σ j,emptyCountColorDerivativeTerm_shift x t u ζ σ j]
    ring
  have hadd {σ : ℝ} (hσ : |σ| = τ) :
      Summable (f (ξ+σ)) ∧
      exp (-σ*s)*(∑' j, f (ξ+σ) j) ≤ a^D*exp (K+a^ε/4) := by
    have htilt : exp (|σ|) ≤ 1+γ/2 := by rw [hσ]; exact ha.2.1
    have htailPole := emptyCountPole_shift x u hγ htilt hp
    have hgap : (x.a:ℝ)^(-ε/2)/2 ≤ γ/2 := by rw [hx]
    obtain ⟨hSum,hSum'⟩ := emptyCount_absoluteSum_le x t u ht hb hε hgap htailPole
    have hK := emptyCount_pressure_shift_le x t u ht hγ htilt hp hstat
    have hs' : s ≤ a := hs.trans (by
      have hδa := mul_nonneg hδ.le ha₀.le
      linarith only [hδa])
    have hQ : σ^2*(4*exp (|σ|)/γ)*s ≤ a^ε/4 := by
      rw [← sq_abs σ,hσ]
      exact (mul_le_mul_of_nonneg_left hs' (by positivity)).trans ha.2.2
    have he : -σ*s+mixedColorPressure x t (fun k => ‖u k‖) (ξ+σ) ≤ K+a^ε/4 := by
      change mixedColorPressure x t (fun k => ‖u k‖) (ξ+σ) ≤ K+σ*s+_ at hK
      linarith only [hK,hQ]
    refine ⟨hSum,?_⟩
    rw [hx] at hSum'
    calc
      _ ≤ exp (-σ*s)*(a^D*exp (mixedColorPressure x t (fun k => ‖u k‖) (ξ+σ))) :=
        mul_le_mul_of_nonneg_left hSum' (exp_pos _).le
      _ = a^D*exp (-σ*s+mixedColorPressure x t (fun k => ‖u k‖) (ξ+σ)) := by
        rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)
  obtain ⟨hplus,hplus'⟩ := hadd (abs_of_pos hτ)
  obtain ⟨hminus,hminus'⟩ := hadd (by rw [abs_neg,abs_of_pos hτ])
  rw [← sub_eq_add_neg] at hminus hminus'
  have hAll := (centeredMoment_tilt_tsum_le (Function.Embedding.refl ℕ) hf hshift hτ m
    (s:=s) (R:=0) (fun _ => abs_nonneg _) hplus hminus).1
  have hNorm (j : ℕ) (w : ℂ) : ‖((j:ℂ)-s)^m*w‖ = |(j:ℝ)-s|^m*‖w‖ := by
    rw [norm_mul,norm_pow,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
  have hOff (j : {j // j ∉ T}) : R ≤ |(j.val:ℝ)-s| := by
    have hw' : (x.a:ℝ)^(1/2+2*ε) ≤ δ*(x.a:ℝ) := by rwa [hx]
    have hs' : s ≤ (1-2*δ)*(x.a:ℝ) := by rwa [hx]
    have hR := window_radius_le hs' hw' j.property
    rwa [hx] at hR
  let incl : {j // j ∉ T} ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have hTail := (centeredMoment_tilt_tsum_le incl hf hshift hτ m hOff hplus hminus).2
  simp only [hNorm]
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine hAll.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  · refine hAll.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  · simp only [← mul_add]
    change (∑' j : {j // j ∉ T}, |(j.val:ℝ)-s|^m*f ξ j.val) ≤ _
    have hR : τ*R = a^ε := by
      unfold τ R
      rw [← rpow_add ha₀]
      congr 1
      ring
    have hD := add_le_add hplus' (by simpa only [neg_neg] using hminus')
    calc
      _ ≤ ((m.factorial:ℝ)/(τ/2)^m)*exp (-τ*R/2)*
          (exp (-τ*s)*(∑' j, f (ξ+τ) j) + exp (τ*s)*(∑' j, f (ξ-τ) j)) := hTail
      _ ≤ ((m.factorial:ℝ)/(τ/2)^m)*exp (-τ*R/2)*(a^D*exp (K+a^ε/4)+a^D*exp (K+a^ε/4)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (((m.factorial:ℝ)/(τ/2)^m)*a^D*2*exp (-a^ε/4))*exp K := by
        have he : exp (-τ*R/2)*exp (K+a^ε/4) = exp (-a^ε/4)*exp K := by
          rw [← exp_add,← exp_add]
          congr 1
          rw [show -τ*R = -(τ*R) by ring,hR]
          ring
        calc
          _ = (((m.factorial:ℝ)/(τ/2)^m)*a^D*2)*(exp (-τ*R/2)*exp (K+a^ε/4)) := by ring
          _ = _ := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (exp_pos _).le

end
end Foulkes.FixedScale.Transition
