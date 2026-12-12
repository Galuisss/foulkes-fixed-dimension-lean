import Foulkes.Transition.ActiveShell.Sample
import Foulkes.Transition.ActiveReal.Geometry

namespace Foulkes.FixedScale.Transition.ActiveShell

open Finset Real Filter Topology Spatial Walls
open LargeBox (Phases)
noncomputable section

variable {r : ℕ} {s : ℕ → Sample r} {a : ℕ → ℝ} {b : ℕ → ℕ} {M : ℝ}

private theorem eventually_mul_rpow_le (ha : Tendsto a atTop atTop) (C : ℝ)
    {p q : ℝ} (hpq : p < q) :
    ∀ᶠ t in atTop, C * (a t)^p ≤ (a t)^q := by
  filter_upwards [ha.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (sub_pos.mpr hpq)).comp ha).eventually_ge_atTop C] with t ht hC
  exact (mul_le_mul_of_nonneg_right hC (rpow_nonneg ht.le _)).trans_eq
    (by simp only [Function.comp_apply]; rw [← rpow_add ht]; congr 1; ring)

private theorem eventually_strength_le (ha : Tendsto a atTop atTop)
    (hgap : ∀ᶠ t in atTop, ((b t-(s t).d:ℕ):ℝ) ≤ (a t)^(1/16:ℝ))
    (htail : UpperBound (fun t => ∏ i : Fin (r+1), width (s t).z.v i.succ)
      (fun t => (a t)^(1/64:ℝ)))
    (hhorizon : UpperBound (fun t => (b t:ℝ)/width (s t).z.v 0)
      (fun t => (a t)^(1/64:ℝ)))
    (hpole : ∀ᶠ t in atTop, (a t)^(-1/64:ℝ) ≤ 1-exp (s t).u) :
    ∀ᶠ t in atTop, strength (s t) (b t) M ≤ (a t)^(1/8:ℝ) := by
  obtain ⟨C,hC,ht⟩ := htail
  obtain ⟨D,hD,hh⟩ := hhorizon
  let K := (4:ℝ)^(r+1)*C
  have hK : 0 < K := by unfold K; positivity
  let E := 2+K*(1+D)
  have hE : 0 < E := by unfold E; positivity
  filter_upwards [ha.eventually_ge_atTop 1,hgap,ht,hh,hpole,
    eventually_mul_rpow_le ha (shellConstant r M*E) (p:=7/64) (q:=1/8) (by norm_num)]
    with t ha₁ hg ht hh hδ hf
  let x := s t
  let A := a t
  have hA : 0 < A := zero_lt_one.trans_le ha₁
  have hA₀ : 0 ≤ A := hA.le
  have hprod : (∏ i : Fin (r+1), width x.z.v i.succ) ≤ C*A^(1/64:ℝ) := ht
  have H₀ : 0 ≤ ∏ i : Fin (r+1), width x.z.v i.succ :=
    prod_nonneg fun i _ => zero_le_one.trans (width_ge x.z.neg i.succ)
  have henv : shellEnvelope x.z.v x.d (b t) ≤ K*A^(5/64:ℝ) := calc
    _ = ((b t-x.d:ℕ):ℝ)*((4:ℝ)^(r+1)*∏ i : Fin (r+1), width x.z.v i.succ) := by
      simp [shellEnvelope,prod_mul_distrib]
    _ ≤ A^(1/16:ℝ)*((4:ℝ)^(r+1)*(C*A^(1/64:ℝ))) :=
      mul_le_mul hg (mul_le_mul_of_nonneg_left hprod (by positivity))
        (mul_nonneg (by positivity) H₀) (rpow_nonneg hA₀ _)
    _ = K*A^(5/64:ℝ) := by
      rw [show (5/64:ℝ)=1/16+1/64 by norm_num,rpow_add hA]
      unfold K
      ring
  have hh' : 1+(b t:ℝ)/width x.z.v 0 ≤ (1+D)*A^(1/64:ℝ) := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_rpow ha₁ (by norm_num)) hh
  have hS : shellScale x.z.v x.d (b t) ≤ E*A^(6/64:ℝ) := by
    have hG := hg.trans (rpow_le_rpow_of_exponent_le ha₁
      (show (1/16:ℝ) ≤ 6/64 by norm_num))
    have hB : shellEnvelope x.z.v x.d (b t)*(1+(b t:ℝ)/width x.z.v 0) ≤
        K*(1+D)*A^(6/64:ℝ) := by
      refine (mul_le_mul henv hh'
        (le_trans zero_le_one (le_add_of_nonneg_right
          (div_nonneg (Nat.cast_nonneg _) (x.z.width_pos 0).le)))
        (mul_nonneg hK.le (rpow_nonneg hA₀ _))).trans_eq ?_
      rw [show (6/64:ℝ)=5/64+1/64 by norm_num,rpow_add hA]
      ring
    unfold shellScale E
    rw [add_mul,two_mul]
    exact add_le_add (add_le_add (one_le_rpow ha₁ (by norm_num)) hG) hB
  have hδ' : 0 < 1-exp x.u := (rpow_pos_of_pos hA _).trans_le hδ
  calc
    _ ≤ (shellConstant r M*(E*A^(6/64:ℝ)))/(1-exp x.u) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (shellConstant_pos r M).le) hδ'.le
    _ ≤ (shellConstant r M*(E*A^(6/64:ℝ)))/A^(-1/64:ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (shellConstant_pos r M).le
        (mul_nonneg hE.le (rpow_nonneg hA₀ _))) (rpow_pos_of_pos hA _) hδ
    _ = shellConstant r M*E*A^(7/64:ℝ) := by
      rw [← mul_assoc,mul_div_assoc,← rpow_sub hA]
      congr 1
      norm_num
    _ ≤ _ := hf

/-- The near-diagonal insertion has a power-saving error on the entire
scaled angular domain, uniformly on the permitted analytic disks. -/
theorem eventually_insertion_error (ha : Tendsto a atTop atTop) (hreg : Regime s M)
    (hgap : ∀ᶠ t in atTop, ((b t-(s t).d:ℕ):ℝ) ≤ (a t)^(1/16:ℝ))
    (htail : UpperBound (fun t => ∏ i : Fin (r+1), width (s t).z.v i.succ)
      (fun t => (a t)^(1/64:ℝ)))
    (hhorizon : UpperBound (fun t => (b t:ℝ)/width (s t).z.v 0)
      (fun t => (a t)^(1/64:ℝ)))
    (hpole : ∀ᶠ t in atTop, (a t)^(-1/64:ℝ) ≤ 1-exp (s t).u)
    (hwidth : ∀ᶠ t in atTop, 2 ≤ width (s t).z.v 0 ∧
      ∀ i : Fin (r+1), 4*width (s t).z.v i.succ ≤ width (s t).z.v 0)
    (hvolume : UpperBound (fun t => (a t)^(63/64:ℝ)) (fun t => volume (s t).z.v)) :
    ∀ᶠ t in atTop, ∀ (V : Phases r) (σ : Equiv.Perm (Fin (r+2))),
      ‖(s t).orbit true σ V‖ ≤ orbitBound r M*‖V‖ →
      ∀ δ ∈ Set.Icc (0:ℝ) (1/4), ∀ p ∈
        disk ((s t).z.v ∘ σ) (slack (s t).z.v ∘ σ) (δ/(1+‖V‖^2)),
      ‖insertion (s t).d (b t) (s t).u ((s t).psi true V) ((s t).phi true V) p-1‖ ≤
        (a t)^(-1/3:ℝ)*(1+‖V‖^2) := by
  obtain ⟨C,hC,hvol⟩ := hvolume
  filter_upwards [ha.eventually_ge_atTop 1,hreg.regular,hwidth,hpole,hvol,
    eventually_strength_le (M:=M) ha hgap htail hhorizon hpole,
    eventually_mul_rpow_le ha C (p:=15/16) (q:=63/64) (by norm_num),
    eventually_mul_rpow_le ha (exp 1+1) (p:=-11/32) (q:=-1/3) (by norm_num)]
    with t ha₁ hw hwidth hpole hvol hstrength habs hcoeff V σ hσ δ hδ p hp
  let x := s t
  let A := a t
  have hA : 0 < A := zero_lt_one.trans_le ha₁
  have hδ' : 0 < 1-exp x.u := (rpow_pos_of_pos hA _).trans_le hpole
  have hu : x.u < 0 := exp_lt_one_iff.mp (sub_pos.mp hδ')
  have hV : A^(15/16:ℝ) ≤ volume x.z.v :=
    le_of_mul_le_mul_left (habs.trans hvol) hC
  have hV' : A^(15/32:ℝ) ≤ √(volume x.z.v) := by
    refine le_trans ?_ (sqrt_le_sqrt hV)
    rw [sqrt_eq_rpow,← rpow_mul hA.le]
    norm_num
  have hst : 0 ≤ strength x (b t) M :=
    div_nonneg (mul_nonneg (shellConstant_pos r M).le
      (zero_le_one.trans (shellScale_ge_one x.z.neg))) hδ'.le
  have hsq : strength x (b t) M ^ 2 ≤ √(volume x.z.v) := calc
    _ ≤ (A^(1/8:ℝ))^2 := pow_le_pow_left₀ hst hstrength 2
    _ = A^(1/4:ℝ) := by rw [← rpow_natCast,← rpow_mul hA.le]; norm_num
    _ ≤ _ := (rpow_le_rpow_of_exponent_le ha₁ (by norm_num : (1/4:ℝ)≤15/32)).trans hV'
  refine (sample_insertion_error x (b t) hw.1 hw.2 hu hwidth.1 hwidth.2 hδ.1 hδ.2 hsq V σ hσ hp).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : strength x (b t) M/√(volume x.z.v) ≤ A^(-11/32:ℝ) := calc
    _ ≤ A^(1/8:ℝ)/A^(15/32:ℝ) :=
      div_le_div₀ (rpow_nonneg hA.le _) hstrength (rpow_pos_of_pos hA _) hV'
    _ = _ := by rw [← rpow_sub hA]; congr 1; norm_num
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans hcoeff

private theorem sample_geometry (hC : ∀ (q : Configuration r) {d : ℕ} {u : ℝ}
      (z : Saddle d (ActiveReal.loads q) u), q.Normal → q.scale ≤ K*q.k →
      2^(r+3) < ActiveReal.loads q 0 → -M ≤ u →
      q.scale ≤ C*volume z.v ∧ volume z.v ≤ C*q.scale ∧
      q.aScale ≤ C*(width z.v 0-1) ∧ width z.v 0 ≤ C*q.aScale ∧
      (∀ i ≠ 0, width z.v i ≤ C*colorScale q) ∧ 1/C ≤ exp (z.v 1))
    (q : Configuration r) (x : Sample r) (hi : x.L = ActiveReal.indices q)
    (hn : q.Normal) (hk : q.scale ≤ K*q.k) (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u) :
    q.scale ≤ C*volume x.z.v ∧ q.aScale ≤ C*(width x.z.v 0-1) ∧
      (∀ i ≠ 0, width x.z.v i ≤ C*colorScale q) := by
  cases x with
  | mk d L u n z =>
    change L = ActiveReal.indices q at hi
    subst L
    have h := hC q z hn hk hw hm
    exact ⟨h.1,h.2.2.1,h.2.2.2.2.1⟩

/-- The insertion estimate specialized to the centered saddles in the
transition range. The width choice includes the original cap. -/
theorem eventually_centered_insertion_error (q : CaseSequence r) {n : ℕ → ℕ}
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k))
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hreg : Regime s M)
    (hcenter : ∀ᶠ t in atTop, ActiveReal.Centered (q t) (n t) (q t).a (s t))
    (hb : ∀ᶠ t in atTop, b t ≤ (q t).b)
    (hgap : ∀ᶠ t in atTop, ((b t-(q t).a:ℕ):ℝ) ≤ ((q t).a:ℝ)^(1/16:ℝ))
    (hpole : ∀ᶠ t in atTop, ((q t).a:ℝ)^(-1/64:ℝ) ≤ 1-exp (s t).u) :
    ∀ᶠ t in atTop, ∀ (V : Phases r) (σ : Equiv.Perm (Fin (r+2))),
      ‖(s t).orbit true σ V‖ ≤ orbitBound r M*‖V‖ →
      ∀ δ ∈ Set.Icc (0:ℝ) (1/4), ∀ p ∈
        disk ((s t).z.v ∘ σ) (slack (s t).z.v ∘ σ) (δ/(1+‖V‖^2)),
      ‖insertion (s t).d (b t) (s t).u ((s t).psi true V) ((s t).phi true V) p-1‖ ≤
        ((q t).a:ℝ)^(-1/3:ℝ)*(1+‖V‖^2) := by
  let A (t : ℕ) := ((q t).a:ℝ)
  have ha' : Tendsto A atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨C,hC,hGeom⟩ := ActiveReal.saddle_geometry r M hK
  obtain ⟨D,hD,hscale⟩ := hscale
  obtain ⟨J,hJ,hh⟩ := hH
  let ε : ℝ := 1/(128*((r:ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1/128 := by
    unfold ε
    exact one_div_le_one_div_of_le (by norm_num)
      (by nlinarith only [Nat.cast_nonneg (α:=ℝ) r])
  have hεp : ε*((r+1:ℕ):ℝ) = 1/128 := by
    unfold ε
    push_cast
    field_simp
  have hHsmall : ∀ᶠ t in atTop, (q t).hScale ≤ (A t)^ε := by
    have hl := ((isLittleO_log_rpow_atTop hε).comp_tendsto ha').bound (show 0 < 1/J by positivity)
    filter_upwards [hh,hl] with t ht hl
    change ‖log (A t)‖ ≤ 1/J*‖(A t)^ε‖ at hl
    rw [Real.norm_of_nonneg (q t).log_a_pos.le,
      Real.norm_of_nonneg (rpow_nonneg (q t).a_pos.le _)] at hl
    exact ht.trans ((mul_le_mul_of_nonneg_left hl hJ.le).trans_eq (by dsimp [A]; field_simp))
  have hpow := eventually_pow_le_aScale q ha hn ⟨J,hJ,hh⟩ (by norm_num : (0:ℝ)<1/64)
  have hg : ∀ᶠ t in atTop, A t ^ (63/64:ℝ) ≤ C*volume (s t).z.v ∧
      A t ^ (63/64:ℝ) ≤ C*width (s t).z.v 0 ∧
      ∀ i : Fin (r+1), width (s t).z.v i.succ ≤ (C*D)*(A t)^ε := by
    filter_upwards [hpow,hreg.regular,hcenter,hk,hscale,hHsmall]
      with t hpow hreg hcenter hk hscale hHs
    have h := sample_geometry hGeom (q t) (s t) hcenter.index (hn t) hk hreg.1 hreg.2
    have hpow' : A t^(63/64:ℝ) ≤ (q t).aScale ∧ A t^(63/64:ℝ) ≤ (q t).scale := by
      norm_num [A] at hpow ⊢
      exact hpow
    have hcolor := (colorScale_le_of_scale_le (hn t) hscale).trans
      (mul_le_mul_of_nonneg_left hHs hD.le)
    refine ⟨hpow'.2.trans h.1,
      hpow'.1.trans (h.2.1.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC.le)),
      fun i => (h.2.2 i.succ (Fin.succ_ne_zero _)).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcolor hC.le
  have hvol : UpperBound (fun t => A t ^ (63/64:ℝ)) (fun t => volume (s t).z.v) :=
    ⟨C,hC,hg.mono fun _ ht => ht.1⟩
  have hwidth : ∀ᶠ t in atTop, 2 ≤ width (s t).z.v 0 ∧
      ∀ i : Fin (r+1), 4*width (s t).z.v i.succ ≤ width (s t).z.v 0 := by
    filter_upwards [hg,((tendsto_rpow_atTop (show (0:ℝ) < 63/64 by norm_num)).comp ha').eventually_ge_atTop (C*2),
      eventually_mul_rpow_le ha' (C*(4*(C*D))) (p:=ε) (q:=63/64) (by linarith)]
      with t ht h2 hs
    refine ⟨le_of_mul_le_mul_left (h2.trans ht.2.1) hC,fun i => ?_⟩
    apply le_of_mul_le_mul_left _ hC
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht.2.2 i)
      (by norm_num)) hC.le).trans ?_
    exact (le_of_eq (by ring : C*(4*(C*D*A t^ε)) = C*(4*(C*D))*A t^ε)).trans
      (hs.trans ht.2.1)
  have htail : UpperBound (fun t => ∏ i : Fin (r+1), width (s t).z.v i.succ)
      (fun t => (A t)^(1/64:ℝ)) := by
    refine ⟨(C*D)^(r+1),by positivity,?_⟩
    filter_upwards [hg,ha'.eventually_ge_atTop 1] with t ht ha₁
    refine (prod_le_prod₀ (fun i _ => ((s t).z.width_pos i.succ).le)
      (fun i _ => ht.2.2 i)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin,mul_pow,← rpow_natCast (A t^ε) (r+1),
      ← rpow_mul (zero_le_one.trans ha₁),hεp]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha₁ (by norm_num)) (by positivity)
  have hhor : UpperBound (fun t => (b t:ℝ)/width (s t).z.v 0) (fun t => (A t)^(1/64:ℝ)) := by
    refine ⟨C*(1+((r:ℝ)+1)*D^2),by positivity,?_⟩
    filter_upwards [hreg.regular,hcenter,hk,hscale,hHsmall,hb,ha'.eventually_ge_atTop 1]
      with t ht hx hk hscale hH hb ha₁
    let x := s t
    have h₀ := (sample_geometry hGeom (q t) x hx.index (hn t) hk ht.1 ht.2).2.1
    have hA₀ : 0 < (q t).aScale := div_pos ((q t).normal_m_pos (hn t)) (q t).scale_pos
    have hwidth₀ : 0 < width x.z.v 0 := x.z.width_pos 0
    have hA : 0 < A t := zero_lt_one.trans_le ha₁
    have hcolor := (colorScale_le_of_scale_le (hn t) hscale).trans
      (mul_le_mul_of_nonneg_left hH hD.le)
    have hsq := pow_le_pow_left₀ (zero_le_one.trans (one_le_colorScale (hn t))) hcolor 2
    have hR : (A t ^ ε)^2 ≤ A t ^ (1/64:ℝ) := by
      rw [← rpow_natCast,← rpow_mul hA.le]
      exact rpow_le_rpow_of_exponent_le ha₁ (by norm_num; linarith)
    have hW : ((q t).b:ℝ)/(q t).aScale ≤ (1+((r:ℝ)+1)*D^2)*A t^(1/64:ℝ) := calc
      _ ≤ _ := width_div_aScale_le (hn t)
      _ ≤ A t^(1/64:ℝ)+((r:ℝ)+1)*(D^2*A t^(1/64:ℝ)) := by
        have h₁ := hH.trans (rpow_le_rpow_of_exponent_le ha₁ (by linarith : ε ≤ 1/64))
        rw [mul_pow] at hsq
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left
          (hsq.trans (mul_le_mul_of_nonneg_left hR (sq_nonneg D))) (by positivity))
      _ = _ := by ring
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) hwidth₀.le) ?_
    have haW : (q t).aScale ≤ C*width x.z.v 0 :=
      h₀.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC.le)
    have hBW : ((q t).b:ℝ)/width x.z.v 0 ≤ C*(((q t).b:ℝ)/(q t).aScale) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hwidth₀ hA₀]
      exact (mul_le_mul_of_nonneg_left haW (Nat.cast_nonneg _)).trans_eq (by ring)
    exact hBW.trans ((mul_le_mul_of_nonneg_left hW hC.le).trans_eq (by ring))
  apply eventually_insertion_error ha' hreg _ htail hhor hpole hwidth hvol
  filter_upwards [hgap,hcenter] with t ht hx
  simpa only [hx.degree] using ht

end
end Foulkes.FixedScale.Transition.ActiveShell
