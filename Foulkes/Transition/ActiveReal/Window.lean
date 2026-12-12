import Foulkes.Transition.ActiveReal.AxisTest
import Foulkes.Transition.Box.CountAxis

namespace Foulkes.FixedScale.Transition.ActiveReal

open Filter Topology Real Spatial

noncomputable section

variable {r : ℕ}

def cap (q : Configuration r) (η : ℝ) : ℕ :=
  min q.b (q.a+⌊η*q.scale⌋₊)

theorem cap_mem (q : Configuration r) (η : ℝ) : q.a ≤ cap q η ∧ cap q η ≤ q.b :=
  ⟨le_min q.a_le_b (Nat.le_add_right _ _),min_le_left _ _⟩

theorem cap_le (q : Configuration r) {η : ℝ} (hη : 0 ≤ η) :
    (cap q η:ℝ) ≤ q.a+η*q.scale := by
  have h : (cap q η:ℝ) ≤ ((q.a+⌊η*q.scale⌋₊ : ℕ):ℝ) := by
    exact_mod_cast (min_le_right q.b (q.a+⌊η*q.scale⌋₊))
  exact h.trans (by
    rw [Nat.cast_add]
    exact add_le_add_right (Nat.floor_le (mul_nonneg hη q.scale_pos.le)) _)

theorem cap_eq_b_of_colorScale_le (q : Configuration r) (hn : q.Normal)
    {K : ℝ} (hK : colorScale q ≤ K) :
    cap q (((r:ℝ)+1)*K) = q.b := by
  apply min_eq_left
  have htop : (q.b:ℝ) ≤ q.a+(((r:ℝ)+1)*K)*q.scale := by
    refine (q.b_le hn).trans ?_
    have h := (k_le_scale_mul_colorScale hn).trans (mul_le_mul_of_nonneg_left hK q.scale_pos.le)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (r:ℝ)+1 by positivity)]
  have hgap : ((q.b-q.a:ℕ):ℝ) ≤ (((r:ℝ)+1)*K)*q.scale := by
    rw [Nat.cast_sub q.a_le_b]
    linarith only [htop]
  have hf := Nat.le_floor hgap
  omega

def UpperTests (s : CaseSequence r) (N : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ᶠ t in atTop, ∀ d ≥ (s t).a,
    ∀ z : Saddle d (loads (s t)) (-((s t).a:ℝ)^(-ε)), (N t:ℝ) < z.countMean

theorem upperTests_of_short_horizon (s : CaseSequence r) (N : ℕ → ℕ)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m/((s t).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun t => (s t).scale) (fun t => (s t).k))
    (hH : UpperBound (fun t => (s t).hScale) (fun t => log (s t).a))
    (hshort : Tendsto (fun t => (s t).hScale/log (s t).a) atTop (𝓝 0))
    (hN : UpperBound (fun t => (N t:ℝ)) (fun t => (s t).a))
    : UpperTests s N := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨D,hD,hN⟩ := hN
  obtain ⟨C,hC,hGeom⟩ := saddle_geometry r 1 hK
  intro ε hε hε'
  have hp : 0 < ε/(2*C*D) := by positivity
  filter_upwards [eventually_regular ha hn hm 1,hk,hN,
    eventually_axis_test s ha hn hH (hScale_tendsto_atTop s hn hm) hC hε hε',
    hshort.eventually (gt_mem_nhds hp)] with t hreg hk hnN hAxis hh
  intro d hd z
  let q := s t
  have ha₁ : (1:ℝ) ≤ q.a := by exact_mod_cast (show 1 ≤ q.a by have := q.a_ge_two; omega)
  have htilt : -1 ≤ -((q.a:ℝ)^(-ε)) :=
    neg_le_neg (rpow_le_one_of_one_le_of_nonpos ha₁ (neg_nonpos.mpr hε.le))
  have hg := hGeom q z (hn t) hk (hreg d hd).lower htilt
  have h := hAxis d hd z.v z.neg hg.2.2.1 hg.2.2.2.1
  have hL : 0 < log (q.a:ℝ) := q.log_a_pos
  have hA : 0 < q.aScale := div_pos (q.normal_m_pos (hn t)) q.scale_pos
  have hh₁ := (div_lt_iff₀ hL).mp hh
  change (q.a:ℝ)/q.aScale < ε/(2*C*D)*log (q.a:ℝ) at hh₁
  have hh₂ := (div_lt_iff₀ hA).mp hh₁
  have hh₃ := mul_lt_mul_of_pos_left hh₂ hD
  have he : (N t:ℝ) < ε/(2*C)*q.aScale*log q.a := by
    apply hnN.trans_lt
    convert hh₃ using 1
    field_simp [hC.ne',hD.ne']
  refine (he.trans_le h).trans_le ?_
  rw [Saddle.countMean,mean_eq_positive_add_axis]
  exact le_add_of_nonneg_left (positiveMean_nonneg z.count z.neg)

theorem exists_eventually_centered (s : CaseSequence r) (N : ℕ → ℕ)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m/((s t).a:ℝ)^2) atTop (𝓝 0))
    (hR : UpperBound (fun t => (s t).scale) (fun t => (s t).a))
    (hupper : UpperTests s N) :
    ∃ M ≥ (1:ℝ),
      (∀ᶠ t in atTop, ∀ n d : ℕ, (s t).a ≤ n → n ≤ N t → (s t).a ≤ d →
        ∃ x : Sample r, Centered (s t) n d x ∧ -M ≤ x.u ∧ x.u < 0) ∧
      ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ {n d : ℕ} (x : Sample r), Centered (s t) n d x →
        n ≤ N t → (s t).a ≤ d → ((s t).a:ℝ)^(-ε) ≤ 1-exp x.u := by
  obtain ⟨C,hC,hR⟩ := hR
  obtain ⟨M,hM,hlow⟩ := exists_low_endpoint r hC
  have hreg := eventually_regular ha hn hm M
  have hr (q : Configuration r) : (1:ℝ) ≤ q.a := by
    exact_mod_cast (show 1 ≤ q.a by have := q.a_ge_two; omega)
  have htilt (q : Configuration r) {ε : ℝ} (hε : 0 < ε) :
      -((q.a:ℝ)^(-ε)) ∈ Set.Icc (-M) (0:ℝ) :=
    ⟨neg_le_neg ((rpow_le_one_of_one_le_of_nonpos (hr q) (neg_nonpos.mpr hε.le)).trans hM),
      neg_nonpos.mpr (rpow_nonneg q.a_pos.le _)⟩
  refine ⟨M,hM,?_,?_⟩
  · have hTest := hupper (1/4) (by norm_num) (by norm_num)
    filter_upwards [hTest,hreg,hR] with t ht hreg hR
    intro n d hn hn' hd
    let q := s t
    have ht' : (n:ℝ) ≤ N t := by exact_mod_cast hn'
    obtain ⟨x,hx,hu⟩ := sample_of_crossing (hreg d hd) (htilt q (by norm_num : 0 < (1/4:ℝ)))
      (fun z => (hlow q d hR (hreg d hd).lower z).trans (by exact_mod_cast hn))
      (fun z => ht'.trans (ht d hd z).le)
    exact ⟨x,hx,hu.1,hu.2.trans_lt (neg_lt_zero.mpr (rpow_pos_of_pos q.a_pos _))⟩
  · intro ε hε
    let γ := min (ε/2) (1/4)
    have hγ : 0 < γ := lt_min (by positivity) (by norm_num)
    have hγ' : γ < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
    have hg : γ < ε := (min_le_left _ _).trans_lt (by linarith)
    have ht := hupper γ hγ hγ'
    have ha' : Tendsto (fun t => ((s t).a:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ha
    have hp : Tendsto (fun t => ((s t).a:ℝ)^(ε-γ)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hg)).comp ha'
    filter_upwards [ht,hreg,hp.eventually_ge_atTop (2:ℝ)] with t ht hrt hpow
    intro n d x hx hn hd
    let q := s t
    let P := (q.a:ℝ)^(-γ)
    let z := (hrt d hd).solve (htilt q hγ)
    have hh : (n:ℝ) < z.countMean := (show (n:ℝ) ≤ N t by exact_mod_cast hn).trans_lt (ht d hd z)
    have hu : x.u < -P := hx.tilt_lt z hh
    have hP : 0 < P := rpow_pos_of_pos q.a_pos _
    have hP' : P ≤ 1 := rpow_le_one_of_one_le_of_nonpos (hr q) (neg_nonpos.mpr hγ.le)
    have he : (q.a:ℝ)^(-ε) ≤ P/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
      have hp := mul_le_mul_of_nonneg_right hpow (rpow_nonneg q.a_pos.le (-ε))
      rw [← rpow_add q.a_pos,show ε-γ+-ε = -γ by ring] at hp
      exact hp
    refine he.trans ((div_le_div_of_nonneg_left hP.le (by positivity)
      (by linarith only [hP'] : 1+P ≤ 2)).trans ?_)
    exact (Box.countPole_ge_ratio hP).trans (sub_le_sub_left (exp_le_exp.mpr hu.le) _)

end
end Foulkes.FixedScale.Transition.ActiveReal
