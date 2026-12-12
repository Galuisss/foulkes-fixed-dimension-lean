import Foulkes.Transition.EmptyComplex.Center
import Foulkes.Transition.ActiveReal.Geometry

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Filter Topology Real Spatial
noncomputable section

private theorem log_power_decay {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Tendsto (fun x : ℝ => x^(-ε)*(log x)^k) atTop (𝓝 0) := by
  apply (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [div_eq_mul_inv,rpow_neg hx.le,rpow_natCast,mul_comm]

/-- The inverse-square logarithmic radius contains each fixed inverse-power
radius for all sufficiently large widths. -/
theorem eventually_power_le_logDiskRadius {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (a n)^(-ε) ≤ c/(log (a n))^2 := by
  filter_upwards [((log_power_decay hε 2).comp ha).eventually (gt_mem_nhds hc),
    (tendsto_log_atTop.comp ha).eventually_ge_atTop 1] with n h hlog
  exact (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hlog))).mpr h.le

theorem eventually_powerDisk_subset_logDisk {r : ℕ} {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (w : ℕ → Fin (r+2) → ℝ) (ν : ℕ → ℝ → Fin (r+2) → ℝ) (hw : ∀ n i, w n i < 0)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, actualDisk (w n) (ν n t) ((a n)^(-ε)) ⊆
      actualDisk (w n) (ν n t) (c/(log (a n))^2) := by
  filter_upwards [eventually_power_le_logDiskRadius ha hc hε] with n h t p hp i
  exact (hp i).trans_le (mul_le_mul_of_nonneg_right h (slack_pos (hw n i)).le)

/-- In the logarithmic horizon the real saddles extend to inverse-log-square
polydiscs with a count displacement of order `aScale`. All constants and
thresholds are uniform in the real interpolation parameter. -/
theorem eventually_exists_center {r : ℕ} (q : CaseSequence r) (ref : ∀ n, ActiveReal.Reference (q n))
    (ν : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hk : UpperBound (fun n => (q n).scale) (fun n => (q n).k))
    (hR : UpperBound (fun n => (q n).scale) (fun n => ((q n).a:ℝ)))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    (hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale))
    (hhead : ∀ᶠ n in atTop, 2^(r+3) < ActiveReal.loads (q n) 0)
    {δ κ η : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hη : 0 < η)
    (hstat : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∀ i, |ν n t i-(ref n).v i| * width (ref n).v i ≤ 1/4) ∧
      2*δ*((q n).a:ℝ) ≤ ((q n).a:ℝ)-s n t ∧
      interpolatedCountMean (q n).a (q n).b (fun i => exp (ν n t i)) t
        (interpolatedCountTilt (q n).a (q n).b (ν n t 0) t (s n t)) = s n t) :
    ∃ c > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      let g := δ*((q n).a:ℝ)
      tiltBound (ν n t) g ≤ min (5*((q n).a:ℝ)^(-ε)) (η*slack (ref n).v (Fin.succ 0)) ∧
      Nonempty (Center (q n).a (q n).b t (ref n).v (ν n t)
        (c/(log (q n).a)^2) (s n t) (κ*(q n).aScale) (tiltBound (ν n t) g)) := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨J,hJ,hR⟩ := hR
  obtain ⟨G,hG,hH⟩ := hH
  obtain ⟨H,hHpos,hH'⟩ := hH'
  obtain ⟨C,hC,hgeom⟩ := ActiveReal.saddle_geometry r 0 hK
  let W := C*(J*G)
  let V := C*J
  let M := (4:ℝ)^(r+3)*(r+2)*W*V
  let c := min (1/16) (κ/(64*M*G))
  let ε := δ/(4*C*H)
  have hW : 0 < W := by unfold W; positivity
  have hV : 0 < V := by unfold V; positivity
  have hM : 0 < M := by unfold M; positivity
  have hc : 0 < c := lt_min (by norm_num) (by unfold M; positivity)
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : 0 < min (min (1/(40*W)) (η/(5*W))) (δ/(160*M*W)) := by
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ha' : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hsmall := ((log_power_decay hε 2).comp ha').eventually (gt_mem_nhds h₁)
  refine ⟨c,hc,ε,hε,?_⟩
  filter_upwards [hk,hR,hH,hH',hhead,hstat,hsmall,
    (tendsto_log_atTop.comp ha').eventually_ge_atTop (max 1 (2*κ*H/δ))] with n hk hR hH hH' hh hs hsmall hlarge
  intro t ht
  let x := q n
  let w := (ref n).v
  let a : ℝ := x.a
  let A := x.aScale
  let L := log a
  let g := δ*a
  let D := κ*A
  let ρ := c/L^2
  let P := a^(-ε)
  let τ := slack w (Fin.succ 0)
  have haa : 0 < a := x.a_pos
  have hA : 0 < A := div_pos (x.normal_m_pos (hn n)) x.scale_pos
  have hP : 0 < P := rpow_pos_of_pos haa _
  have hL : 1 ≤ L := (le_max_left _ _).trans hlarge
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hκlarge : 2*κ*H/δ ≤ L := (le_max_right _ _).trans hlarge
  have hUpper : a ≤ G*A*L := by
    change a/A ≤ G*L at hH
    exact ((div_le_iff₀ hA).mp hH).trans_eq (by ring)
  have hLower : L*A ≤ H*a := by
    change L ≤ H*(a/A) at hH'
    rwa [← mul_div_assoc,le_div_iff₀ hA] at hH'
  have hDg : D ≤ g/2 := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hκlarge) hA.le
    have h' := mul_le_mul_of_nonneg_left hLower hδ.le
    dsimp [D,g]
    apply (mul_le_mul_iff_of_pos_right hHpos).mp
    nlinarith only [h,h']
  obtain ⟨hclose,hgap,hroot⟩ := hs t ht
  have hclose' (i : Fin (r+2)) : |ν n t i-w i| ≤ slack w i/4 := by
    have hi := hclose i
    change |ν n t i-w i| *(slack w i)⁻¹ ≤ 1/4 at hi
    rw [← div_eq_mul_inv,div_le_iff₀ (slack_pos ((ref n).neg i))] at hi
    exact hi.trans_eq (by ring)
  have hg := hgeom x (ref n) (hn n) hk hh (by norm_num : -(0:ℝ) ≤ 0)
  have hVbound : volume w ≤ V*a :=
    hg.2.1.trans ((mul_le_mul_of_nonneg_left hR hC.le).trans_eq (by unfold V; ring))
  have hB : colorScale x ≤ (J*G)*L :=
    (colorScale_le_of_scale_le (hn n) hR).trans
      ((mul_le_mul_of_nonneg_left hH hJ.le).trans_eq (by ring))
  have hWbound : width w (Fin.succ 0) ≤ W*L :=
    (hg.2.2.2.2.1 _ (Fin.succ_ne_zero _)).trans
      ((mul_le_mul_of_nonneg_left hB hC.le).trans_eq (by unfold W; ring))
  have hMbound : meanMajorant w ≤ M*a*L := by
    unfold meanMajorant M
    have he := mul_le_mul hWbound hVbound
      (zero_le_one.trans (volume_ge (ref n).neg)) (mul_nonneg hW.le hLpos.le)
    calc
      _ = (4:ℝ)^(r+3)*(r+2)*(width w (Fin.succ 0)*volume w) := by ring
      _ ≤ (4:ℝ)^(r+3)*(r+2)*(W*L*(V*a)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hτpos : 0 < τ := slack_pos ((ref n).neg _)
  have hτbound : 1 ≤ τ*(W*L) := by
    have h := mul_le_mul_of_nonneg_left hWbound hτpos.le
    change τ*τ⁻¹ ≤ _ at h
    rwa [mul_inv_cancel₀ hτpos.ne'] at h
  have hν : -w 0 ≤ 2*(-ν n t 0) := by
    have hc₀ := (le_abs_self _).trans (hclose' 0)
    linarith only [hc₀,slack_le_neg w 0,(ref n).neg 0]
  have hHead : 1 ≤ 2*(-ν n t 0)*(C*A) := by
    calc
      _ ≤ (-w 0)*width w 0 := width_lower (ref n).neg 0
      _ ≤ (-w 0)*(C*A) := mul_le_mul_of_nonneg_left hg.2.2.2.1 (neg_nonneg.mpr ((ref n).neg 0).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hν (mul_nonneg hC.le hA.le)
  have hRate : L ≤ (2*C*H)*(-ν n t 0)*a := by
    calc
      _ ≤ L*(2*(-ν n t 0)*(C*A)) := le_mul_of_one_le_right hLpos.le hHead
      _ = (2*C*(-ν n t 0))*(L*A) := by ring
      _ ≤ (2*C*(-ν n t 0))*(H*a) := mul_le_mul_of_nonneg_left hLower
        (by have h := (neg_pos.mpr ((ref n).neg 0)).le.trans hν; nlinarith only [h,hC])
      _ = _ := by ring
  have hTilt : tiltBound (ν n t) g ≤ 5*P := by
    unfold tiltBound P
    rw [rpow_def_of_pos haa]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    dsimp [g,ε]
    rw [show L * (-(δ/(4*C*H))) = -(L*δ)/(4*C*H) by ring,
      le_div_iff₀ (by positivity : 0 < 4*C*H)]
    have hr := mul_le_mul_of_nonneg_right hRate hδ.le
    change ν n t 0*(δ*a)/2*(4*C*H) ≤ -(L*δ)
    linarith only [hr]
  change P*L^2 < min (min (1/(40*W)) (η/(5*W))) (δ/(160*M*W)) at hsmall
  have hPL : P*L ≤ P*L^2 := by
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hLpos.le]) hP.le
  obtain ⟨⟨hsmall₁,hsmallη⟩,hsmall₂⟩ := lt_min_iff.mp hsmall |>.imp_left lt_min_iff.mp
  have hPole (B : ℝ) (hB : P*L ≤ B/(5*W)) : 5*P ≤ B*τ := by
    rw [le_div_iff₀ (by positivity : 0 < 5*W)] at hB
    apply (mul_le_mul_iff_of_pos_right (mul_pos hW hLpos)).mp
    have hBpos : 0 ≤ B := (by positivity : 0 ≤ P*L*(5*W)).trans hB
    have hh := mul_le_mul_of_nonneg_left hτbound hBpos
    linarith only [hB,hh]
  have hPole₁ : tiltBound (ν n t) g ≤ τ/8 := by
    refine hTilt.trans ((hPole (1/8) (hPL.trans (hsmall₁.le.trans_eq ?_))).trans_eq (by ring))
    rw [div_div]; ring
  have hPoleη := hTilt.trans (hPole η (hPL.trans hsmallη.le))
  have hContract : 32*meanMajorant w*tiltBound (ν n t) g ≤ τ*g := by
    rw [lt_div_iff₀ (by positivity : 0 < 160*M*W)] at hsmall₂
    have hTpos : 0 ≤ tiltBound (ν n t) g := by unfold tiltBound; positivity
    have he : 32*meanMajorant w*tiltBound (ν n t) g ≤ 160*M*P*a*L :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hMbound (by norm_num)) hTilt hTpos
        (by positivity)).trans_eq (by ring)
    refine he.trans ?_
    apply (mul_le_mul_iff_of_pos_right (mul_pos hW hLpos)).mp
    have h₁ := mul_le_mul_of_nonneg_right hsmall₂.le haa.le
    have h₂ := mul_le_mul_of_nonneg_left hτbound (show 0 ≤ g by unfold g; positivity)
    dsimp [g] at *
    linarith only [h₁,h₂]
  have hρ : 0 < ρ := div_pos hc (sq_pos_of_pos hLpos)
  have hρ' : ρ ≤ 1/16 := by
    exact (div_le_self hc.le (by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L+1 by positivity)])).trans
      (min_le_left _ _)
  have hMove : 64*meanMajorant w*ρ ≤ D := by
    have hc' : 64*M*G*c ≤ κ := by
      have he : c ≤ κ/(64*M*G) := min_le_right _ _
      simpa only [mul_comm c (64*M*G)] using (le_div_iff₀ (by positivity)).mp he
    have h := mul_le_mul_of_nonneg_right hMbound (show 0 ≤ 64*ρ by positivity)
    have h' := mul_le_mul_of_nonneg_left hUpper (show 0 ≤ 64*M*c*L by positivity)
    have h'' := mul_le_mul_of_nonneg_right hc' (show 0 ≤ A*L^2 by positivity)
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hLpos)).mp
    have eh := mul_le_mul_of_nonneg_right h (sq_nonneg L)
    change _ ≤ (M*a*L)*(64*(c/L^2))*L^2 at eh
    rw [show (M*a*L)*(64*(c/L^2))*L^2 = (64*M*c*L)*a by field_simp] at eh
    dsimp [D]
    linarith only [eh,h',h'']
  refine ⟨le_min hTilt hPoleη,exists_center ((by have := x.a_ge_two; omega) : 1 ≤ x.a) x.a_le_b ht
    (ref n).neg (ref n).strict.antitone hclose' (mul_pos hδ haa) (mul_pos hκ hA) hDg ?_
    hρ hρ' hroot hPole₁ hContract hMove⟩
  exact (show 2*g = 2*δ*((q n).a:ℝ) by unfold g a x; ring).le.trans hgap

end
end Foulkes.FixedScale.Transition.EmptyComplex
