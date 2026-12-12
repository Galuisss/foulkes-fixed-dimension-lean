import Foulkes.Transition.EmptyTaylor.Centered
import Foulkes.Transition.EmptyTaylor.Scale

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Real
noncomputable section

variable {r : ℕ}

def phaseRadius (x : Configuration r) : ℝ := 1/(2*((x.b:ℝ)+2))

def atomFactor (C κ : ℝ) : ℝ := exp (1+2*C*(κ+1))

def realTail (x : Configuration r) (ν s₀ : ℝ) : ℝ :=
  exp (ν*((x.a:ℝ)+1-s₀))

def exponentBound (x : Configuration r) (ν s₀ C κ R h : ℝ) : ℝ :=
  let W := atomFactor C κ*realTail x ν s₀
  12*C*W*(R^2/x.aScale)+32*C^2*W*(h/phaseRadius x)*R

private theorem scale_le_omega (x : Configuration r) {ν s₀ C : ℝ}
    (hν : ν < 0) (hC : 0 < C) (hA : 0 < x.aScale)
    (hg : 1/(4*C*x.aScale) ≤ 1-exp ν) :
    EmptySign.scale ν x.a x.b s₀ ≤ 4*C*EmptySign.omega x ν s₀ := by
  have hgap := sub_pos.mpr (exp_lt_one_iff.mpr hν)
  have hw : (1-exp ν)⁻¹ ≤ 4*C*x.aScale :=
    (inv_le_comm₀ (by positivity : 0 < 4*C*x.aScale) hgap).mp (by simpa only [one_div] using hg)
  rw [EmptySign.scale_eq_exp_width]
  unfold EmptySign.omega
  have hx : 0 ≤ exp (ν*((x.a:ℝ)-s₀))*(1-exp ν^(x.b-x.a)) :=
    mul_nonneg (exp_pos _).le (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hν.le)))
  have h := mul_le_of_le_one_left (inv_nonneg.mpr hgap.le) (exp_le_one_iff.mpr hν.le)
  exact (mul_le_mul_of_nonneg_right (h.trans hw) hx).trans_eq (by ring)

/-- Disk bounds at a complex stationary count and a spatial shift.
The exact count equation is imposed at the unshifted spatial point. -/
theorem actual_disk_bound (x : Configuration r) {p s ξ v : ℂ} {ν s₀ C κ R t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hC : 0 < C) (hκ : 0 ≤ κ)
    (hA : 0 < x.aScale) (hR : 0 < R) (hRA : R ≤ x.aScale/2)
    (hν₀ : 1/(C*x.aScale) ≤ -ν) (hν₁ : -ν ≤ C/x.aScale) (hν₂ : -ν ≤ 1)
    (hνd : 1/((x.b:ℝ)+2) ≤ -ν/2)
    (hs₀ : 0 ≤ s₀) (hs₁ : s₀ ≤ (x.a:ℝ)+1)
    (hp : ‖p-(ν:ℂ)‖ ≤ phaseRadius x)
    (hs : ‖s-(s₀:ℂ)‖ ≤ κ*x.aScale) (hv : ‖v‖ ≤ phaseRadius x/2)
    (hξ : ξ = EmptyComplex.tilt x.a x.b t p s)
    (hW : atomFactor C κ*realTail x ν s₀ ≤ 1/2)
    (hE : exponentBound x ν s₀ C κ R ‖v‖ ≤ 1) :
    let F := multiplier x (p+v) s ξ t
    let G := insertionMultiplier x (p+v) s ξ t
    let M := 24*C*atomFactor C κ*exp 1
    (DifferentiableOn ℂ F (Metric.closedBall 0 R) ∧
      ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖F u‖ ≤ exp 1) ∧
    (DifferentiableOn ℂ G (Metric.closedBall 0 R) ∧
      ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖G u‖ ≤ M*EmptySign.omega x ν s₀) := by
  dsimp only
  let A := x.aScale
  let P := phaseRadius x
  let B := atomFactor C κ
  let W := B*realTail x ν s₀
  have hP : 0 < P := by dsimp [P,phaseRadius]; positivity
  have hB : 0 < B := exp_pos _
  have hW₀ : 0 ≤ W := mul_nonneg hB.le (exp_pos _).le
  have hnear (u : ℂ) (hu : u ∈ Metric.closedBall (0:ℂ) P) :
      ‖p+u-(ν:ℂ)‖ ≤ 1/((x.b:ℝ)+2) := by
    have hU : ‖u‖ ≤ P := by simpa using hu
    rw [show p+u-(ν:ℂ) = (p-(ν:ℂ))+u by ring]
    refine (norm_add_le _ _).trans ((add_le_add hp hU).trans_eq ?_)
    dsimp [P,phaseRadius]
    field_simp; norm_num
  have hgeom (u : ℂ) (hu : u ∈ Metric.closedBall (0:ℂ) P) :=
    head_near_bounds hA hC hν₀ hν₁ hν₂ ((hnear u hu).trans hνd)
  have hν : ν < 0 := by linarith only [(div_pos zero_lt_one (mul_pos hC hA)).trans_le hν₀]
  have hAtom (u : ℂ) (hu : u ∈ Metric.closedBall (0:ℂ) P) {T : ℝ} (hT : 0 ≤ T) (hTA : T ≤ A) :
      atomBound (p+u) s x.a T ≤ W :=
    atomBound_le_of_near hA hC hκ hT hTA hs₀ hs₁ x.a_le_b (hnear u hu) (hgeom u hu).2.2.1 hs
  have hv' : v ∈ Metric.closedBall (0:ℂ) P := by
    have he : ‖v‖ ≤ P := hv.trans (by linarith only [hP])
    simpa using he
  have hgeom' := hgeom v hv'
  have hAtom' := hAtom v hv' hA.le le_rfl
  have htilt := phase_tilt_diff_le x p s ht hP hW₀ hW
    (fun u hu => (hgeom u hu).2.1) (fun u hu => hAtom u hu le_rfl hA.le)
    (fun u hu => (hgeom u hu).2.2.2.2) hv
  rw [← hξ] at htilt
  obtain ⟨hF,hFb⟩ := multiplier_disk_bound x (ξ:=ξ) hgeom'.2.1 ht hA hRA (hAtom'.trans hW)
  have hpole : 0 < 1-exp ((p+v).re) := sub_pos.mpr (exp_lt_one_iff.mpr hgeom'.2.1)
  have hquad : (3*atomBound (p+v) s x.a A/(1-exp ((p+v).re)))*(R/A)^2 ≤
      12*C*W*(R^2/A) := by
    have hL : 0 < 1/(4*C*A) := by positivity
    have h := div_le_div₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hW₀)
      (mul_le_mul_of_nonneg_left hAtom' (by norm_num)) hL hgeom'.2.2.2.1
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg (R/A))).trans_eq ?_
    field_simp
    ring
  have hFb' (u : ℂ) (hu : u ∈ Metric.closedBall (0:ℂ) R) : ‖multiplier x (p+v) s ξ t u‖ ≤ exp 1 := by
    refine (hFb u hu).trans (exp_le_exp.mpr ?_)
    have hlin := mul_le_mul_of_nonneg_right htilt hR.le
    dsimp only [exponentBound] at hE
    change 12*C*W*(R^2/A)+32*C^2*W*(‖v‖/P)*R ≤ 1 at hE
    linarith only [hquad,hlin,hE]
  have h0 : atomBound (p+v) 0 x.a 0 ≤ W := by
    have ha : (0:ℝ) ≤ (x.a:ℝ)+1 := by positivity
    have he := atomBound_le_of_near (n:=x.a) (s:=0) (s₀:=0) hA hC hκ (R:=0)
      le_rfl hA.le le_rfl ha x.a_le_b (hnear v hv') hgeom'.2.2.1
      (by simp [mul_nonneg hκ hA.le])
    refine he.trans ?_
    unfold W B realTail
    have hh := exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_self ((x.a:ℝ)+1) hs₀) hν.le)
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hh hB.le
  have h1 := hAtom v hv' hR.le (hRA.trans (by linarith only [hA]))
  have hsum : atomBound (p+v) 0 x.a 0+atomBound (p+v) s x.a R ≤
      2*B*exp (ν*((x.a:ℝ)+1-s₀)) := (add_le_add h0 h1).trans_eq (by unfold W realTail; ring)
  obtain ⟨hD,hDb⟩ := axisDifference_scale_bound x hν hgeom'.1 (h0.trans hW) (h1.trans hW) hsum
  have hL := (head_near_bounds (p:=(ν:ℂ)) hA hC hν₀ hν₁ hν₂
    (by simp [show 0 ≤ -ν/2 by linarith only [hν]])).2.2.2.1
  rw [Complex.ofReal_re] at hL
  have hScale := scale_le_omega x (s₀:=s₀) hν hC hA hL
  refine ⟨⟨hF,hFb'⟩,⟨hF.mul hD,?_⟩⟩
  intro u hu
  unfold insertionMultiplier
  rw [norm_mul]
  have hDb' := (hDb u hu).trans (mul_le_mul_of_nonneg_left hScale (mul_nonneg (by norm_num) hB.le))
  have h := mul_le_mul (hFb' u hu) hDb' (norm_nonneg _) (exp_pos 1).le
  exact h.trans_eq (by unfold B; ring)

end
end Foulkes.FixedScale.Transition.EmptyTaylor
