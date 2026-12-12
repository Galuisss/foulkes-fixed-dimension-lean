import Foulkes.Transition.EmptyTaylor.Disk
import Foulkes.Transition.EmptyTaylor.Reference

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Filter Topology Real Spatial
noncomputable section

variable {r : ℕ}

private theorem one_div_aScale_le {x : Configuration r} {δ : ℝ}
    (hA : (x.a:ℝ)^(1-δ) ≤ x.aScale) : 1/x.aScale ≤ (x.a:ℝ)^(-1+δ) := by
  refine (one_div_le_one_div_of_le (rpow_pos_of_pos x.a_pos _) hA).trans_eq ?_
  rw [one_div,← rpow_neg x.a_pos.le]
  congr 1
  ring

private theorem one_div_sqrt_aScale_le {x : Configuration r} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : (x.a:ℝ)^(1-δ) ≤ x.aScale) : 1/√x.aScale ≤ (x.a:ℝ)^(-1/2+δ) := by
  have ha : (1:ℝ) ≤ x.a := by exact_mod_cast ((by decide : 1 ≤ 2).trans x.a_ge_two)
  have h := one_div_le_one_div_of_le (sqrt_pos.mpr (rpow_pos_of_pos x.a_pos _)) (sqrt_le_sqrt hA)
  refine h.trans ?_
  rw [sqrt_eq_rpow,← rpow_mul x.a_pos.le,one_div,← rpow_neg x.a_pos.le]
  exact rpow_le_rpow_of_exponent_le ha (by linarith only [hδ])

private theorem phase_ratio_power {x : Configuration r} {v : ℂ} {C ε δ : ℝ}
    (hA : (x.a:ℝ)^(1-δ) ≤ x.aScale) (hδ : 0 ≤ δ)
    (hD : (x.b:ℝ)+2 ≤ (x.a:ℝ)^(1+δ))
    (hv : ‖v‖ ≤ C^2*(x.a:ℝ)^ε/(x.aScale*√x.aScale)) :
    ‖v‖/phaseRadius x ≤ 2*C^2*(x.a:ℝ)^(-1/2+ε+3*δ) := by
  let a : ℝ := x.a
  have hd : 0 ≤ (x.b:ℝ)+2 := by positivity
  have hN : 0 ≤ C^2*a^ε := mul_nonneg (sq_nonneg _) (rpow_nonneg x.a_pos.le _)
  have hi := mul_le_mul (one_div_aScale_le hA) (one_div_sqrt_aScale_le hδ hA)
    (div_nonneg zero_le_one (sqrt_nonneg _)) (rpow_nonneg x.a_pos.le _)
  have hA' := (rpow_pos_of_pos x.a_pos (1-δ)).trans_le hA
  calc
    _ = ‖v‖*(2*((x.b:ℝ)+2)) := by unfold phaseRadius; simp [div_eq_mul_inv]
    _ ≤ (C^2*a^ε/(x.aScale*√x.aScale))*(2*((x.b:ℝ)+2)) :=
      mul_le_mul_of_nonneg_right hv (mul_nonneg (by norm_num) hd)
    _ = (2*C^2*a^ε)*((1/x.aScale)*(1/√x.aScale))*((x.b:ℝ)+2) := by
      field_simp
    _ ≤ (2*C^2*a^ε)*(a^(-1+δ)*a^(-1/2+δ))*a^(1+δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hD hd (by positivity)
    _ = _ := by
      rw [show (2*C^2*a^ε)*(a^(-1+δ)*a^(-1/2+δ))*a^(1+δ) =
        (2*C^2)*(a^ε*(a^(-1+δ)*a^(-1/2+δ))*a^(1+δ)) by ring]
      rw [← rpow_add x.a_pos,← rpow_add x.a_pos,← rpow_add x.a_pos]
      congr 2
      ring

private theorem tail_power {x : Configuration r} {ν s₀ C D η : ℝ}
    (hA : 0 < x.aScale) (hC : 0 < C) (hD : 0 < D) (hη : 0 < η)
    (hH : log x.a ≤ D*x.hScale) (hν : 1/(C*x.aScale) ≤ -ν)
    (hs₁ : s₀ ≤ (1-η)*(x.a:ℝ)) :
    realTail x ν s₀ ≤ (x.a:ℝ)^(-(η/(C*D))) := by
  unfold realTail
  rw [rpow_def_of_pos x.a_pos]
  apply exp_le_exp.mpr
  have hs : η*(x.a:ℝ) ≤ (x.a:ℝ)+1-s₀ := by linarith only [hs₁]
  have hν₀ : 0 ≤ -ν := (div_pos zero_lt_one (mul_pos hC hA)).le.trans hν
  have h := mul_le_mul hν hs (mul_nonneg hη.le x.a_pos.le) hν₀
  have h' := mul_le_mul_of_nonneg_left hH (div_nonneg hη.le (mul_nonneg hC.le hD.le))
  unfold Configuration.hScale at h'
  have he :
      η/(C*D)*(D*((x.a:ℝ)/x.aScale)) = (1/(C*x.aScale))*(η*(x.a:ℝ)) := by
    field_simp
  linarith only [h,h',he]

/-- The power radii in the empty-count range satisfy the actual
holomorphic disk bounds uniformly over the complex centers and the
normalized reference phases. The spatial disk exponent may be chosen
independently of the phase exponent. -/
theorem eventually_actual_disk_bound_wide (q : CaseSequence r) (ref : ℕ → Sample r) (ν s₀ : ℕ → ℝ)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hR : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    {C D η κ ε τ : ℝ} (hC : 1 ≤ C) (hD : 0 < D) (hη : 0 < η) (hκ : 0 ≤ κ)
    (hε : 0 < ε) (hτ : 0 < τ) (hε₀ : ε ≤ 1/32) (hε₁ : 16*ε ≤ η/(C*D))
    (hH₁ : ∀ᶠ n in atTop, log (q n).a ≤ D*(q n).hScale)
    (hν : ∀ᶠ n in atTop, 1/(C*(q n).aScale) ≤ -ν n ∧ -ν n ≤ C/(q n).aScale)
    (hs₀ : ∀ᶠ n in atTop, 0 ≤ s₀ n ∧ s₀ n ≤ (1-η)*((q n).a:ℝ))
    (href : ∀ᶠ n in atTop, (q n).m ≤ (ref n).w 0 ∧
      (q n).aScale ≤ C*width (ref n).z.v 0 ∧ width (ref n).z.v 0 ≤ C*(q n).aScale) :
    ∀ᶠ n in atTop, ∀ {t : ℝ}, t ∈ Set.Icc 0 1 → ∀ {p s ξ : ℂ},
      ‖p-(ν n:ℂ)‖ ≤ C*((q n).a:ℝ)^(-τ)/(q n).aScale →
      ‖s-(s₀ n:ℂ)‖ ≤ κ*(q n).aScale →
      ξ = EmptyComplex.tilt (q n).a (q n).b t p s →
      ∀ V : LargeBox.Phases r, ‖V‖ ≤ ((q n).a:ℝ)^ε →
      let v := ((ref n).phi false V 0:ℂ)*Complex.I
      let F := multiplier (q n) (p+v) s ξ t
      let G := insertionMultiplier (q n) (p+v) s ξ t
      let R := ((q n).a:ℝ)^(1/2+4*ε)
      let M := 24*C*atomFactor C κ*exp 1
      (DifferentiableOn ℂ F (Metric.closedBall 0 R) ∧
        ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖F u‖ ≤ exp 1) ∧
      (DifferentiableOn ℂ G (Metric.closedBall 0 R) ∧
        ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖G u‖ ≤ M*EmptySign.omega (q n) (ν n) (s₀ n)) := by
  let β := η/(C*D)
  let δ := min ε τ/16
  let B := atomFactor C κ
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hβ : 0 < β := div_pos hη (mul_pos hC' hD)
  have hδ : 0 < δ := div_pos (lt_min hε hτ) (by norm_num)
  have hδε : δ ≤ ε/16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδτ : δ ≤ τ/16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hB : 0 < B := exp_pos _
  have hεβ : 16*ε ≤ β := hε₁
  have ha' : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have hPow {e : ℝ} (he : 0 < e) : Tendsto (fun n => ((q n).a:ℝ)^e) atTop atTop :=
    (tendsto_rpow_atTop he).comp ha'
  have hSmall {e : ℝ} (he : 0 < e) (K : ℝ) :
      ∀ᶠ n in atTop, K*((q n).a:ℝ)^(-e) ≤ 1 := by
    have h := ((tendsto_rpow_neg_atTop he).comp ha').const_mul K
    rw [mul_zero] at h
    exact h.eventually_le_const zero_lt_one
  have hHbig : ∀ᶠ n in atTop, 2*C*D ≤ log (q n).a :=
    (tendsto_log_atTop.comp ha').eventually_ge_atTop _
  have hRA := (hPow (e:=1/2-4*ε-δ) (by linarith only [hε₀,hδε])).eventually_ge_atTop (2:ℝ)
  have hA' := (hPow (e:=1-δ) (by linarith only [hε₀,hδε])).eventually_ge_atTop C
  filter_upwards [eventually_pow_le_aScale q ha hn hH hδ,eventually_degree_power q ha hn hR hH hδ,
    hH₁,hν,hs₀,href,hHbig,hRA,hA',hSmall (half_pos hε) (4*C^2),hSmall (half_pos hτ) (2*C),
    hSmall hβ (2*B),
    hSmall (by positivity : 0 < β/4) ((12*C+64*C^4)*B)] with
    n hA hDg hH₁ hν hs₀ href hHbig hRA hA' hsp hspatial hsw hse
  intro t ht p s ξ hp hs hξ V hV
  dsimp only
  let x := q n
  let a : ℝ := x.a
  let A := x.aScale
  let R := a^(1/2+4*ε)
  let v := ((ref n).phi false V 0:ℂ)*Complex.I
  have ha₁ : 1 ≤ a := by
    change (1:ℝ) ≤ x.a
    exact_mod_cast ((by decide : 1 ≤ 2).trans x.a_ge_two)
  have ha₀ := x.a_pos
  have hA₀ : 0 < A := (rpow_pos_of_pos ha₀ _).trans_le hA.1
  have hR₀ : 0 < R := rpow_pos_of_pos ha₀ _
  have hLarge : 2*C ≤ x.hScale := by
    have h := (le_div_iff₀ hD).mpr (hHbig.trans hH₁)
    rwa [mul_comm D, mul_div_cancel_right₀ _ hD.ne'] at h
  have hν₂ : -ν n ≤ 1 := hν.2.trans (div_le_one hA₀ |>.mpr (hA'.trans hA.1))
  have hνd : 1/((x.b:ℝ)+2) ≤ -ν n/2 := by
    have hd : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
    have hh : 2*C*A ≤ a := by
      change 2*C ≤ a/A at hLarge
      exact (le_div_iff₀ hA₀).mp hLarge
    have he := div_le_div_of_nonneg_right hν.1 (by norm_num : (0:ℝ) ≤ 2)
    refine (one_div_le_one_div_of_le (by positivity : 0 < 2*C*A)
      (hh.trans (by linarith only [hd]))).trans ?_
    change (1/(C*A))/2 ≤ -ν n/2 at he
    rwa [div_div,show C*A*2 = 2*C*A by ring] at he
  have hRA' : R ≤ A/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    have h := mul_le_mul_of_nonneg_left hRA hR₀.le
    rw [← rpow_add ha₀,show 1/2+4*ε+(1/2-4*ε-δ) = 1-δ by ring] at h
    exact (by simpa only [mul_comm] using h.trans hA.1)
  have htail : realTail x (ν n) (s₀ n) ≤ a^(-β) :=
    tail_power hA₀ hC' hD hη hH₁ hν.1 hs₀.2
  have hW : atomFactor C κ*realTail x (ν n) (s₀ n) ≤ 1/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    have h := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2*B by positivity)
    change 2*B*a^(-β) ≤ 1 at hsw
    exact (show B*realTail x (ν n) (s₀ n)*2 ≤ 2*B*a^(-β) by linarith only [h]).trans hsw
  have hp' : ‖p-(ν n:ℂ)‖ ≤ phaseRadius x := by
    unfold phaseRadius
    rw [le_div_iff₀ (by positivity : 0 < 2*((x.b:ℝ)+2))]
    have hi := one_div_aScale_le hA.1
    have hp₁ : ‖p-(ν n:ℂ)‖*(2*((x.b:ℝ)+2)) ≤ (2*C)*a^(-τ+2*δ) := by
      calc
        _ ≤ (C*a^(-τ)/A)*(2*((x.b:ℝ)+2)) := mul_le_mul_of_nonneg_right hp (by positivity)
        _ = (2*C*a^(-τ))*(1/A)*((x.b:ℝ)+2) := by ring
        _ ≤ (2*C*a^(-τ))*a^(-1+δ)*a^(1+δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hDg (by positivity) (by positivity)
        _ = _ := by
          rw [show (2*C*a^(-τ))*a^(-1+δ)*a^(1+δ) = (2*C)*(a^(-τ)*a^(-1+δ)*a^(1+δ)) by ring,
            ← rpow_add ha₀,← rpow_add ha₀]
          congr 2
          ring
    have hh : -τ+2*δ ≤ -(τ/2) := by linarith only [hτ,hδτ]
    exact hp₁.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha₁ hh)
      (by positivity : 0 ≤ 2*C)).trans hspatial)
  have hv : ‖v‖ ≤ C^2*a^ε/(A*√A) :=
    (reference_phase_le x (ref n) hC hA₀ href.1 href.2.1 href.2.2 V).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (sq_nonneg C)) (by positivity))
  have hvP : ‖v‖/phaseRadius x ≤ 2*C^2*a^(-1/2+5*ε/4) := by
    exact (phase_ratio_power hA.1 hδ.le hDg hv).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha₁
        (by linarith only [hε,hδε])) (by positivity))
  have hv' : ‖v‖ ≤ phaseRadius x/2 := by
    have hP : 0 < phaseRadius x := by unfold phaseRadius; positivity
    have hh : -1/2+5*ε/4 ≤ -(ε/2) := by linarith only [hε₀]
    have he := hvP.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha₁ hh)
      (show 0 ≤ 2*C^2 by positivity))
    have hsp' : 2*C^2*a^(-(ε/2)) ≤ 1/2 := by linarith only [hsp]
    have hc := (div_le_iff₀ hP).mp (he.trans hsp')
    linarith only [hc]
  have hSq : R^2/A ≤ a^(8*ε+δ) := by
    rw [div_eq_mul_inv]
    have hi := one_div_aScale_le hA.1
    rw [one_div] at hi
    refine (mul_le_mul_of_nonneg_left hi (sq_nonneg R)).trans_eq ?_
    dsimp only [R]
    rw [← rpow_mul_natCast ha₀.le,← rpow_add ha₀]
    congr 1
    push_cast
    ring
  have hW' : B*realTail x (ν n) (s₀ n) ≤ B*a^(-β) := mul_le_mul_of_nonneg_left htail hB.le
  have hE : exponentBound x (ν n) (s₀ n) C κ R ‖v‖ ≤ 1 := by
    have hK : 0 ≤ 12*C := by positivity
    have hJ : 0 ≤ 32*C^2 := by positivity
    have hu : 0 ≤ ‖v‖/phaseRadius x := div_nonneg (norm_nonneg _) (by unfold phaseRadius; positivity)
    have hq' := mul_le_mul (mul_le_mul_of_nonneg_left hW' hK) hSq
      (div_nonneg (sq_nonneg R) hA₀.le) (by positivity)
    have hl' := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hW' hJ) hvP hu (by positivity)) hR₀.le
    have hq : 12*C*(B*realTail x (ν n) (s₀ n))*(R^2/A) ≤ 12*C*B*a^(-β/4) := by
      refine hq'.trans ?_
      rw [show 12*C*(B*a^(-β))*a^(8*ε+δ) = (12*C*B)*(a^(-β)*a^(8*ε+δ)) by ring,
        ← rpow_add ha₀]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha₁
        (by linarith only [hεβ,hβ,hδε])) (by positivity)
    have hl : 32*C^2*(B*realTail x (ν n) (s₀ n))*(‖v‖/phaseRadius x)*R ≤ 64*C^4*B*a^(-β/4) := by
      refine hl'.trans ?_
      change 32*C^2*(B*a^(-β))*(2*C^2*a^(-1/2+5*ε/4))*a^(1/2+4*ε) ≤ _
      rw [show 32*C^2*(B*a^(-β))*(2*C^2*a^(-1/2+5*ε/4))*a^(1/2+4*ε) =
        (64*C^4*B)*(a^(-β)*a^(-1/2+5*ε/4)*a^(1/2+4*ε)) by ring,
        ← rpow_add ha₀,← rpow_add ha₀]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha₁
        (by linarith only [hεβ,hβ])) (by positivity)
    change (12*C+64*C^4)*B*a^(-(β/4)) ≤ 1 at hse
    unfold exponentBound
    change 12*C*(B*realTail x (ν n) (s₀ n))*(R^2/A) +
      32*C^2*(B*realTail x (ν n) (s₀ n))*(‖v‖/phaseRadius x)*R ≤ 1
    have he : (12*C*B*a^(-β/4)+64*C^4*B*a^(-β/4)) ≤ 1 := by
      rwa [show 12*C*B*a^(-β/4)+64*C^4*B*a^(-β/4) = (12*C+64*C^4)*B*a^(-(β/4)) by
        rw [neg_div]
        ring]
    exact (add_le_add hq hl).trans he
  have hs₁ : s₀ n ≤ (x.a:ℝ)+1 := by
    have hh := mul_nonneg hη.le ha₀.le
    linarith only [hh,hs₀.2]
  exact actual_disk_bound x ht hC' hκ hA₀ hR₀ hRA' hν.1 hν.2 hν₂ hνd hs₀.1 hs₁
    hp' hs hv' hξ hW hE


/-- The disk and phase exponents are the same in this specialization. -/
theorem eventually_actual_disk_bound (q : CaseSequence r) (ref : ℕ → Sample r) (ν s₀ : ℕ → ℝ)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hR : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    {C D η κ ε : ℝ} (hC : 1 ≤ C) (hD : 0 < D) (hη : 0 < η) (hκ : 0 ≤ κ)
    (hε : 0 < ε) (hε₀ : ε ≤ 1/32) (hε₁ : 16*ε ≤ η/(C*D))
    (hH₁ : ∀ᶠ n in atTop, log (q n).a ≤ D*(q n).hScale)
    (hν : ∀ᶠ n in atTop, 1/(C*(q n).aScale) ≤ -ν n ∧ -ν n ≤ C/(q n).aScale)
    (hs₀ : ∀ᶠ n in atTop, 0 ≤ s₀ n ∧ s₀ n ≤ (1-η)*((q n).a:ℝ))
    (href : ∀ᶠ n in atTop, (q n).m ≤ (ref n).w 0 ∧
      (q n).aScale ≤ C*width (ref n).z.v 0 ∧ width (ref n).z.v 0 ≤ C*(q n).aScale) :
    ∀ᶠ n in atTop, ∀ {t : ℝ}, t ∈ Set.Icc 0 1 → ∀ {p s ξ : ℂ},
      ‖p-(ν n:ℂ)‖ ≤ C*((q n).a:ℝ)^(-ε)/(q n).aScale →
      ‖s-(s₀ n:ℂ)‖ ≤ κ*(q n).aScale →
      ξ = EmptyComplex.tilt (q n).a (q n).b t p s →
      ∀ V : LargeBox.Phases r, ‖V‖ ≤ ((q n).a:ℝ)^ε →
      let v := ((ref n).phi false V 0:ℂ)*Complex.I
      let F := multiplier (q n) (p+v) s ξ t
      let G := insertionMultiplier (q n) (p+v) s ξ t
      let R := ((q n).a:ℝ)^(1/2+4*ε)
      let M := 24*C*atomFactor C κ*exp 1
      (DifferentiableOn ℂ F (Metric.closedBall 0 R) ∧
        ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖F u‖ ≤ exp 1) ∧
      (DifferentiableOn ℂ G (Metric.closedBall 0 R) ∧
        ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖G u‖ ≤ M*EmptySign.omega (q n) (ν n) (s₀ n)) :=
  eventually_actual_disk_bound_wide q ref ν s₀ ha hn hR hH hC hD hη hκ hε hε hε₀ hε₁ hH₁ hν hs₀ href

end
end Foulkes.FixedScale.Transition.EmptyTaylor
