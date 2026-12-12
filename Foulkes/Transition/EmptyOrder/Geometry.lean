import Foulkes.Transition.EmptyOrder.Real
import Foulkes.Transition.ActiveReal.Geometry
import Foulkes.Transition.ReferenceChart

namespace Foulkes.FixedScale.Transition.EmptyOrder

open Filter Topology Real Spatial

noncomputable section

variable {r : ℕ}

/-- The reference head exceeds the colored widths by any fixed factor
in the transition range. -/
theorem eventually_reference_head_separated (s : CaseSequence r)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m/((s t).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun t => (s t).scale) (fun t => (s t).k))
    (hR : UpperBound (fun t => (s t).scale) (fun t => (s t).a))
    (hH : UpperBound (fun t => (s t).hScale) (fun t => log (s t).a)) :
    ∀ᶠ t in atTop, ∀ z : Sample r,
      z.d = (s t).a → z.u = 0 → z.L = ActiveReal.indices (s t) →
      ∀ j ≠ 0, z.z.v j/6 ≤ z.z.v 0 := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨J,hJ,hR⟩ := hR
  obtain ⟨G,hG,hHe⟩ := hH
  obtain ⟨C,hC,hgeom⟩ := ActiveReal.saddle_geometry r 0 hK
  let P := 12*C^2*J*G
  have hP : 0 < P := by dsimp [P]; positivity
  have ha' : Tendsto (fun t => ((s t).a:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have hlim := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto ha').bound
    (one_div_pos.mpr hP)
  filter_upwards [hk,hR,hHe,hlim,ActiveReal.eventually_regular ha hn hm 0,
    eventually_pow_le_aScale s ha hn ⟨G,hG,hHe⟩ (ε:=1/2) (by norm_num)] with t hk hR hH hlim hreg hA
  intro z hd hu hL
  let q := s t
  have hW : z.w = ActiveReal.loads q := by
    funext i
    change (z.L i:ℝ)+1 = (ActiveReal.indices (s t) i:ℝ)+1
    rw [hL]
  let v : ActiveReal.Reference q := ⟨z.z.v,le_rfl,z.z.neg,z.z.strict,hd ▸ z.z.fits,by
    intro i
    change load (parts (r+2) (s t).a 2) 0 z.z.v i = ActiveReal.loads q i
    rw [← hd,← hu,← hW]
    exact z.z.eqs i⟩
  have hg := hgeom q v (hn t) hk (hreg q.a le_rfl).lower (by simp)
  have hB : colorScale q ≤ (J*G)*log q.a :=
    (colorScale_le_of_scale_le (hn t) hR).trans ((mul_le_mul_of_nonneg_left hH hJ.le).trans_eq (by ring))
  have he : P*log q.a ≤ q.aScale := by
    change ‖log (q.a:ℝ)‖ ≤ (1/P)*‖(q.a:ℝ)^(1/2:ℝ)‖ at hlim
    rw [norm_of_nonneg q.log_a_pos.le,norm_of_nonneg (rpow_nonneg q.a_pos.le _),one_div,
      inv_mul_eq_div,le_div_iff₀ hP,mul_comm] at hlim
    refine hlim.trans ?_
    simpa only [show 1-(1/2:ℝ) = 1/2 by norm_num] using hA.1
  have hsep (j : Fin (r+2)) (hj : j ≠ 0) : 12*width z.z.v j ≤ width z.z.v 0 := by
    have hl := hg.2.2.1
    have hu := hg.2.2.2.2.1 j hj
    change q.aScale ≤ C*(width z.z.v 0-1) at hl
    change width z.z.v j ≤ C*colorScale q at hu
    have h1 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 12*C^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 12*C by positivity)
    apply le_of_mul_le_mul_left _ hC
    dsimp only [P] at he
    linarith only [h1,h2,hl,he,hC]
  have hh := hsep (1:Fin (r+2)) (by
    rw [show (1:Fin (r+2)) = (0:Fin (r+1)).succ from Fin.ext rfl]
    exact Fin.succ_ne_zero _)
  exact reference_head_separated z (by linarith only [hh,width_ge z.z.neg 1]) hsep

/-- The polynomial bounds with base `2*(b+2)` are polynomial in `a`
on every normal transition sequence. -/
theorem eventually_weyl_base_le_a_sq (s : CaseSequence r)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hR : UpperBound (fun t => (s t).scale) (fun t => (s t).a))
    (hH : UpperBound (fun t => (s t).hScale) (fun t => log (s t).a)) :
    ∀ᶠ t in atTop, 2*(((s t).b:ℝ)+2) ≤ ((s t).a:ℝ)^2 := by
  obtain ⟨J,hJ,hR⟩ := hR
  obtain ⟨G,hG,hH⟩ := hH
  let P := ((r:ℝ)+1)*J^2*G
  have hP : 0 < P := by dsimp [P]; positivity
  have ha' : Tendsto (fun t => ((s t).a:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have he := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).comp_tendsto ha').bound
    (one_div_pos.mpr (show 0 < 4*P by positivity))
  filter_upwards [hR,hH,ha'.eventually_ge_atTop (8:ℝ),he] with t hR hH ha₈ he
  let q := s t
  have hB := (colorScale_le_of_scale_le (hn t) hR).trans (mul_le_mul_of_nonneg_left hH hJ.le)
  have hK := (k_le_scale_mul_colorScale (hn t)).trans
    (mul_le_mul hR hB (zero_le_one.trans (one_le_colorScale (hn t))) (mul_nonneg hJ.le q.a_pos.le))
  have hp : 4*P*log q.a ≤ q.a := by
    change ‖log (q.a:ℝ)‖ ≤ (1/(4*P))*‖(q.a:ℝ)^(1:ℝ)‖ at he
    rw [rpow_one,norm_of_nonneg q.log_a_pos.le,norm_of_nonneg q.a_pos.le,one_div,inv_mul_eq_div,
      le_div_iff₀ (show 0 < 4*P by positivity),mul_comm] at he
    exact he
  have h₁ := mul_le_mul_of_nonneg_right hp q.a_pos.le
  have h₂ := mul_le_mul_of_nonneg_left hK (show (0:ℝ) ≤ r+1 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right ha₈ q.a_pos.le
  dsimp only [P] at h₁
  nlinarith only [q.b_le (hn t),ha₈,h₁,h₂,h₃]


theorem referenceChart_near (z : Sample r) (v : Fin (r+2) → ℝ)
    (hv : ∀ i, |v i| ≤ 1/2) (i : Fin (r+2)) :
    |referenceChart z.z.v v i-z.z.v i| ≤ slack z.z.v i/2 := by
  rw [show referenceChart z.z.v v i-z.z.v i = slack z.z.v i*v i by
    unfold referenceChart slack
    ring,abs_mul,abs_of_pos (slack_pos z.z.neg i)]
  exact (mul_le_mul_of_nonneg_left (hv i) (slack_pos z.z.neg i).le).trans_eq (by ring)

theorem real_weyl_a_polynomial (x : Configuration r) (w : Fin (r+2) → ℝ)
    (hbase : 2*((x.b:ℝ)+2) ≤ (x.a:ℝ)^2)
    (hgap : ∀ i j, i < j → 1/(2*((x.b:ℝ)+2))^(3*r+15) ≤ exp (w i)-exp (w j))
    (hPole : ∀ i, 1/(2*((x.b:ℝ)+2)) ≤ 1-exp (w i)) :
    let N := (3*r+15)*(r+2)*(r+2)+(r+2)
    exp (-2*(N:ℝ)*log x.a) ≤
      inversionWeyl true (exp ∘ w)*inversionSingletons true (exp ∘ w) := by
  dsimp only
  let N := (3*r+15)*(r+2)*(r+2)+(r+2)
  let D := 2*((x.b:ℝ)+2)
  have hD : 1 ≤ D := by unfold D; linarith only [Nat.cast_nonneg (α:=ℝ) x.b]
  have hW := real_weyl_polynomial hD w hgap hPole
  have h := pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg (x.a:ℝ)))
    (inv_anti₀ (zero_lt_one.trans_le hD) hbase) N
  refine le_trans ?_ (h.trans hW)
  have he : exp (-2*(N:ℝ)*log x.a) = (((x.a:ℝ)^2)⁻¹)^N := by
    rw [show -2*(N:ℝ)*log x.a = -(N:ℝ)*log ((x.a:ℝ)^2) by
      rw [log_pow]; push_cast; ring,neg_mul,exp_neg,exp_nat_mul,exp_log (sq_pos_of_pos x.a_pos),inv_pow]
  rw [he]

end
end Foulkes.FixedScale.Transition.EmptyOrder
