import Foulkes.Transition.ActiveReal.MeanChange
import Foulkes.Transition.ActiveReal.Classification

namespace Foulkes.FixedScale.Transition.ActiveReal

open Filter Topology Real Spatial

noncomputable section

variable {r : ℕ}

private theorem log_power_tail (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => x^(-ε)*log x^k) atTop (𝓝 0) := by
  apply (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [div_eq_mul_inv,rpow_neg hx.le,rpow_natCast]
  rw [mul_comm]

/-- At a power-sized count tilt in the logarithmic horizon, the actual
positive-color count is at least the reference count up to little-oh of `a`. -/
theorem eventually_referenceMean_lower (s : CaseSequence r)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m/((s t).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun t => (s t).scale) (fun t => (s t).k))
    (hR : UpperBound (fun t => (s t).scale) (fun t => (s t).a))
    (hH : UpperBound (fun t => (s t).hScale) (fun t => log (s t).a))
    (hH' : UpperBound (fun t => log (s t).a) (fun t => (s t).hScale))
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ t in atTop, ∀ d ≥ (s t).a, ∀ v : Reference (s t),
      ∀ z : Saddle d (loads (s t)) (-((s t).a:ℝ)^(-ε)),
        referenceMean (s t) v - τ*(s t).a ≤ positiveMean d (-((s t).a:ℝ)^(-ε)) z.v := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨J,hJ,hR⟩ := hR
  obtain ⟨G,hG,hH⟩ := hH
  obtain ⟨D,hD,hH'⟩ := hH'
  obtain ⟨C,hC,hgeom⟩ := saddle_geometry r 1 hK
  let δ := 1/(2*C*D)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let Q := max 1 (C*J)
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  let V := Saddle.volumeConstant r 1*(r+3)
  let E := 1+2*(2^(r+2)*Saddle.lowerConstant r 1)*V
  let T := ((r:ℝ)+2)*(2^(r+4)*exp (1/2))*E*V*J
  let L := ((r:ℝ)+2)*Q*(1+log (2*Q)) + 2^(r+3)*Q
  let R := 2*(C*J*G)^2*Q
  have hB₀ : 0 ≤ log (2*Q) := log_nonneg (by linarith only [hQ])
  have hL : 0 < L := by
    have hp : 0 < 1+log (2*Q) := by positivity
    dsimp [L]
    positivity
  have hT : 0 < T := by
    have := Saddle.lowerConstant_pos r 1
    unfold T E V Saddle.volumeConstant
    positivity
  have hRR : 0 < R := by dsimp [R]; positivity
  have hconst : 0 < (L+T)*R := by positivity
  have htail : Tendsto (fun x : ℝ => (x^(-ε)*(1+log x)+x^(-δ))*log x^2) atTop (𝓝 0) := by
    have h := ((log_power_tail 2 hε).add (log_power_tail 3 hε)).add (log_power_tail 2 hδ)
    simp only [add_zero] at h
    exact h.congr (fun x => by ring)
  have ha' : Tendsto (fun t => ((s t).a:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have hsmall := (htail.comp ha').eventually (gt_mem_nhds (div_pos (sq_pos_of_pos hτ) hconst))
  have hsq := ((tendsto_rpow_neg_atTop (show 0 < 2*δ by positivity)).comp ha').eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hk,hR,hH,hH',eventually_regular ha hn hm 1,hsmall,hsq] with
    t hk hR hH hH' hreg hsmall hsq
  intro d hd v z
  let q := s t
  let a : ℝ := q.a
  let P := a^(-ε)
  have hP : 0 < P := rpow_pos_of_pos q.a_pos _
  have ha₁ : (1:ℝ) ≤ q.a := by exact_mod_cast (show 1 ≤ q.a by have := q.a_ge_two; omega)
  have htilt : -1 ≤ -P := neg_le_neg (rpow_le_one_of_one_le_of_nonpos ha₁ (neg_nonpos.mpr hε.le))
  have hw := (hreg d hd).lower
  have hgv := hgeom q v (hn t) hk hw (by norm_num)
  have hgz := hgeom q z (hn t) hk hw htilt
  have hVV {w : Fin (r+2) → ℝ} (h : volume w ≤ C*q.scale) : volume w ≤ Q*a :=
    h.trans ((mul_le_mul_of_nonneg_left hR hC.le).trans
      (by unfold a; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) q.a_pos.le))
  have hB : colorScale q ≤ (J*G)*log a := by
    have h := colorScale_le_of_scale_le (hn t) hR
    exact h.trans ((mul_le_mul_of_nonneg_left hH hJ.le).trans_eq (by ring))
  have hA : 0 < q.aScale := div_pos (q.normal_m_pos (hn t)) q.scale_pos
  have hv0 : log a ≤ (-v.v 0)*(C*D*a) := by
    have h := (width_lower v.neg 0).trans
      (mul_le_mul_of_nonneg_left hgv.2.2.2.1 (neg_nonneg.mpr (v.neg 0).le))
    have hc := mul_le_mul_of_nonneg_right h (show 0 ≤ log a from q.log_a_pos.le)
    have hH₀ : log a*q.aScale ≤ D*a := by
      change log a ≤ D*(a/q.aScale) at hH'
      rwa [← mul_div_assoc,le_div_iff₀ hA] at hH'
    have hh := mul_le_mul_of_nonneg_left hH₀
      (mul_nonneg (neg_nonneg.mpr (v.neg 0).le) hC.le)
    linarith only [hc,hh]
  have hTlt : v.v 0/2*a ≤ -δ*log a := by
    unfold δ
    rw [show -(1/(2*C*D))*log a = -(log a)/(2*C*D) by ring,
      le_div_iff₀ (by positivity : 0 < 2*C*D)]
    linarith only [hv0]
  have hvt : exp (v.v 0/2*a) ≤ a^(-δ) := by
    exact (exp_le_exp.mpr hTlt).trans_eq (by rw [rpow_def_of_pos q.a_pos,mul_comm])
  have hvt₀ : exp (v.v 0*a) ≤ 1/2 := by
    have h : v.v 0*a ≤ -(2*δ)*log a := by linarith only [hTlt]
    refine (exp_le_exp.mpr h).trans ?_
    rw [← mul_comm,← rpow_def_of_pos q.a_pos]
    exact hsq.le
  have hMean : mean (parts (r+2) d 2) 0 v.v ≤ L*a*(1+log a) := by
    have hv := hVV hgv.2.1
    have hlog : log (2*volume v.v) ≤ log (2*Q)+log a := by
      rw [← log_mul (by positivity : (2:ℝ)*Q ≠ 0) q.a_pos.ne']
      exact log_le_log (mul_pos (by norm_num) v.volume_pos) (by linarith only [hv])
    have hp : 0 ≤ log (2*volume v.v) := log_nonneg
      (by linarith only [volume_ge v.neg])
    have h1 := mul_le_mul hv hlog hp (mul_nonneg hQp.le q.a_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2^(r+3) by positivity)
    have h3 : 0 ≤ a*log a := mul_nonneg q.a_pos.le q.log_a_pos.le
    have h5 : 0 ≤ ((r:ℝ)+2)*Q*a := by have := q.a_pos; positivity
    have h4 := mul_nonneg (show 0 ≤ ((r:ℝ)+2)*Q*log (2*Q)+2^(r+3)*Q by positivity) h3
    refine (total_mean_le_volume_log le_rfl v.neg).trans ?_
    dsimp only [L]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ r+2 by positivity),h2,h4,h5]
  let F := a^(-ε)*(1+log a)+a^(-δ)
  have hF : 0 ≤ F := by
    have := q.log_a_pos
    dsimp [F,P]
    positivity
  have henergy : energy (parts (r+2) d 2) (-P) z.v 0 v.v ≤ (L+T)*a*F := by
    have he := reference_energy_le v z hd hw (by norm_num) htilt hvt₀
    simp only [neg_neg] at he
    change _ ≤ P*mean (parts (r+2) d 2) 0 v.v +
      ((r:ℝ)+2)*(2^(r+4)*exp (1/2))*E*V*q.scale*exp (v.v 0/2*a) at he
    have h := mul_le_mul hR hvt (exp_pos _).le (mul_nonneg hJ.le q.a_pos.le)
    have hh := mul_le_mul_of_nonneg_left h
      (show 0 ≤ ((r:ℝ)+2)*(2^(r+4)*exp (1/2))*E*V by
        have := Saddle.lowerConstant_pos r 1
        unfold E V Saddle.volumeConstant
        positivity)
    have hh' := mul_le_mul_of_nonneg_left hMean hP.le
    have he1 := mul_nonneg hL.le (mul_nonneg q.a_pos.le (rpow_nonneg q.a_pos.le (-δ)))
    have he2 := mul_nonneg hT.le (mul_nonneg q.a_pos.le
      (mul_nonneg hP.le (by linarith only [q.log_a_pos] : 0 ≤ 1+log a)))
    refine he.trans ?_
    dsimp only [T,F,P] at *
    linarith only [hh,hh',he1,he2]
  have hi : (1:Fin (r+2)) ≠ 0 := by
    rw [show (1:Fin (r+2)) = (0:Fin (r+1)).succ from Fin.ext rfl]
    exact Fin.succ_ne_zero _
  have hvar {d' : ℕ} {u : ℝ} (w : Saddle d' (loads q) u)
      (hw₁ : width w.v 1 ≤ C*colorScale q) (hW : volume w.v ≤ Q*a) :
      positiveVariance d u w.v ≤ (C*J*G)^2*Q*a*log a^2 := by
    have hb : width w.v 1 ≤ C*J*G*log a :=
      hw₁.trans ((mul_le_mul_of_nonneg_left hB hC.le).trans_eq (by ring))
    have h := mul_le_mul (pow_le_pow_left₀ (w.width_pos 1).le hb 2) hW w.volume_pos.le (sq_nonneg _)
    exact (positiveVariance_le d w.count w.neg w.strict.antitone).trans (h.trans_eq (by ring))
  have hzv := hvar z (hgz.2.2.2.2.1 1 hi) (hVV hgz.2.1)
  have hvv := hvar v (hgv.2.2.2.2.1 1 hi) (hVV hgv.2.1)
  have hvar' : positiveVariance d (-P) z.v+positiveVariance d 0 v.v ≤ R*a*log a^2 := by
    unfold R
    linarith only [hzv,hvv]
  have hvar₀ : 0 ≤ positiveVariance d (-P) z.v+positiveVariance d 0 v.v := by
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro α hα
    · exact (curvature_pos (logAt_neg z.count z.neg
        (nonsingleton _ _ α (Finset.mem_filter.mp hα).1))).le
    · exact (curvature_pos (logAt_neg v.count v.neg
        (nonsingleton _ _ α (Finset.mem_filter.mp hα).1))).le
  have hDiff := (positiveMean_change (d:=d) z.count le_rfl z.neg v.neg).trans
      (mul_le_mul henergy hvar' hvar₀ (mul_nonneg (mul_nonneg (by linarith only [hL,hT])
        q.a_pos.le) hF))
  have hsmall' : (L+T)*R*(F*log a^2) ≤ τ^2 := by
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hconst).mp hsmall.le)
  have hsq : (positiveMean d (-P) z.v-positiveMean d 0 v.v)^2 ≤ (τ*a)^2 := by
    refine hDiff.trans ?_
    have h := mul_le_mul_of_nonneg_right hsmall' (sq_nonneg a)
    nlinarith only [h]
  have hAbs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hτ.le q.a_pos.le)).mp
    (by simpa only [sq_abs] using hsq)
  have hMono := positiveMean_degree_mono hd le_rfl v.neg
  unfold referenceMean
  linarith only [hMono,hAbs,neg_le_abs (positiveMean d (-P) z.v-positiveMean d 0 v.v)]

/-- Any count ceiling (a+o(a)) is below the strict test under the
active reference condition in the logarithmic horizon. -/
theorem upperTests_of_reference_active (s : CaseSequence r) (N : ℕ → ℕ)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m/((s t).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun t => (s t).scale) (fun t => (s t).k))
    (hR : UpperBound (fun t => (s t).scale) (fun t => (s t).a))
    (hH : UpperBound (fun t => (s t).hScale) (fun t => log (s t).a))
    (hH' : UpperBound (fun t => log (s t).a) (fun t => (s t).hScale))
    (hRef : ReferenceActive s)
    (hN : ∀ τ > (0:ℝ), ∀ᶠ t in atTop, (N t:ℝ) ≤ (1+τ)*(s t).a) :
    UpperTests s N := by
  obtain ⟨K,hK,hke⟩ := hk
  obtain ⟨G,hG,hHe⟩ := hH
  obtain ⟨C,hC,hgeom⟩ := saddle_geometry r 1 hK
  intro ε hε hε'
  let τ := ε/(8*C*G)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hlow := eventually_referenceMean_lower s ha hn hm ⟨K,hK,hke⟩ hR ⟨G,hG,hHe⟩ hH' hε hτ
  filter_upwards [hke,hHe,eventually_regular ha hn hm 1,eventually_reference ha hn hm,
    hRef τ hτ,hN τ hτ,hlow,eventually_axis_test s ha hn ⟨G,hG,hHe⟩
      (hScale_tendsto_atTop s hn hm) hC hε hε'] with t hk hH hr hv hRef hN hlow haxis
  intro d hd z
  let q := s t
  let P := (q.a:ℝ)^(-ε)
  let v := hv.some
  have ha₁ : (1:ℝ) ≤ q.a := by exact_mod_cast (show 1 ≤ q.a by have := q.a_ge_two; omega)
  have ht : -1 ≤ -P := neg_le_neg (rpow_le_one_of_one_le_of_nonpos ha₁ (neg_nonpos.mpr hε.le))
  have hg := hgeom q z (hn t) hk (hr d hd).lower ht
  have hax := haxis d hd z.v z.neg hg.2.2.1 hg.2.2.2.1
  have hpos := hlow d hd v z
  have href := hRef v
  have hA : 0 < q.aScale := div_pos (q.normal_m_pos (hn t)) q.scale_pos
  have hh : (q.a:ℝ) ≤ G*q.aScale*log q.a := by
    change (q.a:ℝ)/q.aScale ≤ G*log q.a at hH
    exact ((div_le_iff₀ hA).mp hH).trans_eq (by ring)
  have hmargin : 4*τ*(q.a:ℝ) ≤ ε/(2*C)*q.aScale*log q.a := by
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*τ)).trans_eq ?_
    dsimp [τ]
    field_simp [hC.ne',hG.ne']
    ring
  rw [Saddle.countMean,mean_eq_positive_add_axis]
  have hp := mul_pos hτ q.a_pos
  linarith only [hN,hax,hpos,href,hmargin,hp]

end
end Foulkes.FixedScale.Transition.ActiveReal
