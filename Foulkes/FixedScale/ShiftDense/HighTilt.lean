import Foulkes.FixedScale.ShiftSparse.Gain
import Foulkes.FixedScale.Spatial.LocalLimit
import Foulkes.Transition.Box.SaddleCountScale

namespace Foulkes.FixedScale.ShiftDense

open Filter Topology Real Parts Spatial Foulkes.Finite
noncomputable section

variable {r : ℕ}

def headScale (s : Sample r) (R : ℝ) := s.w 0/R

private theorem sample_sorted (x : Configuration r) (s : Sample r)
    (hL : s.L = youngShifted (fun i => x.rows i.succ)) :
    StrictAnti s.L ∧ StrictAnti s.w := by
  have h : StrictAnti s.L := hL ▸ youngShifted_strictAnti _ (fun _ _ h =>
    x.sorted (Fin.succ_le_succ_iff.mpr h))
  refine ⟨h,fun i j hij => ?_⟩
  have hh : (s.L j:ℝ) < s.L i := Nat.cast_lt.mpr (h hij)
  unfold Sample.w
  linarith only [hh]

private theorem sample_load_ge (s : Sample r) (i : Fin (r+2)) : 1 ≤ s.w i :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

private theorem choose_tilt_cap (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ exp (-M)*(1+Saddle.lowerConstant r 0/ε)^(r+2) ≤ ε := by
  let J := (1+Saddle.lowerConstant r 0/ε)^(r+2)
  have hJ : 0 < J := by unfold J; have := Saddle.lowerConstant_pos r 0; positivity
  let M := 1+log (1+J/ε)
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg
    (le_add_of_nonneg_right (div_nonneg hJ.le hε.le)))
  refine ⟨M,hM,?_⟩
  change exp (-M)*J ≤ ε
  have h : log (J/ε) ≤ M := by
    have hp := log_le_log (div_pos hJ hε) (le_add_of_nonneg_left zero_le_one)
    exact hp.trans (le_add_of_nonneg_left zero_le_one)
  have hh := exp_le_exp.mpr (neg_le_neg h)
  rw [exp_neg (log (J/ε)),exp_log (div_pos hJ hε),inv_div] at hh
  exact (mul_le_mul_of_nonneg_right hh hJ.le).trans_eq (div_mul_cancel₀ _ hJ.ne')

private theorem log_twice_succ_le {a : ℝ} (ha : 2 ≤ a) : log (2*(a+1)) ≤ 3*log a := by
  have a₀ : 0 < a := zero_lt_two.trans_le ha
  have h : 2*(a+1) ≤ a^3 := by nlinarith only [ha,sq_nonneg (a-2),mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg a)]
  exact (log_le_log (by positivity) h).trans_eq (by rw [log_pow]; norm_num)

structure HighCountSaddles (x : ℕ → Configuration r) where
  s : ℕ → Sample r
  M : ℝ
  data : ∀ᶠ t in atTop, (s t).d = (x t).a ∧ (s t).n = (x t).a+1 ∧
    (s t).L = youngShifted (fun i => (x t).rows i.succ)
  regime : Regime s M
  count : CountWindow s true
  width_small : Tendsto (fun t => width (s t).z.v 0*log ((x t).a:ℝ)/((x t).a:ℝ)) atTop (𝓝 0)
  row_small : ∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2
  pole : ∀ᶠ t in atTop, 1/((x t).a:ℝ) ≤ -(s t).u
  gain : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
    (x t).hScale ≤ K*(((x t).a:ℝ)/width (s t).z.v 0)

/-- Starting at the adaptive count tilt, increase the cost until the
count mean is exactly the required first dense layer. -/
theorem high_count_saddles (x : ℕ → Configuration r) (base : ℕ → Sample r) (R : ℕ → ℝ)
    (ha : Tendsto (fun t => (x t).a) atTop atTop)
    (hdata : ∀ᶠ t in atTop, (base t).d = (x t).a ∧
      (base t).L = youngShifted (fun i => (x t).rows i.succ))
    (hrow : Tendsto (fun t => (base t).w 0) atTop atTop)
    (hrowSmall : Tendsto (fun t => (base t).w 0/((x t).a:ℝ)^2) atTop (𝓝 0))
    (hR : ∀ᶠ t in atTop, Scale (base t).w (R t)) {C K : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hRupper : ∀ᶠ t in atTop, R t ≤ C*(x t).a)
    (hA : Tendsto (fun t => headScale (base t) (R t)*log ((x t).a:ℝ)/((x t).a:ℝ)) atTop (𝓝 0))
    (hbase : ∀ᶠ t in atTop, (base t).u = -(log ((x t).a:ℝ)/headScale (base t) (R t)))
    (hbaseSmall : Tendsto (fun t => log ((x t).a:ℝ)/headScale (base t) (R t)) atTop (𝓝 0))
    (hmean : ∀ᶠ t in atTop, ((x t).a:ℝ)+1 ≤ (base t).z.countMean)
    (hGain : ∀ᶠ t in atTop, (x t).hScale ≤ K*(((x t).a:ℝ)/headScale (base t) (R t))) :
    Nonempty (HighCountSaddles x) := by
  classical
  let A (t : ℕ) := headScale (base t) (R t)
  let a (t : ℕ) := ((x t).a:ℝ)
  let ε := 1/(4*((2:ℝ)^(r+2)*C*2))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨M,hM,hsmall⟩ := choose_tilt_cap r hε
  have hat : Tendsto a atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hlog := tendsto_log_atTop.comp hat
  let F (t : ℕ) (s : Sample r) : Prop :=
    s.d = (base t).d ∧ s.L = (base t).L ∧ s.n = (x t).a+1 ∧
      -M ≤ s.u ∧ s.u ≤ (base t).u ∧ s.z.countMean = (s.n:ℝ)
  have hAxis := hA.const_mul (3*(r+2:ℝ)*(1+Saddle.lowerConstant r 0*2^(r+2)))
  rw [mul_zero] at hAxis
  have hfound : ∀ᶠ t in atTop, ∃ s : Sample r, F t s := by
    filter_upwards [hdata,hR,hRupper,hbase,hmean,hrow.eventually_gt_atTop (2^(r+3)),
      hrowSmall.eventually (gt_mem_nhds (endpoint_pos r M)),
      hat.eventually_ge_atTop (2*buffer r),hbaseSmall.eventually (gt_mem_nhds hM),
      hAxis.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with
      t hdt hRt hCR hbt hmt hwt hwSmall hdLarge huSmall hAxisSmall
    have had : 0 < a t := (x t).a_pos
    have ha2 : 2 ≤ a t := by change (2:ℝ) ≤ (x t).a; exact_mod_cast (x t).a_ge_two
    have hstrict := (sample_sorted (x t) (base t) hdt.2).2
    have hA₁ : 1 ≤ A t := hRt.head_ratio_ge_one hstrict.antitone (sample_load_ge _ 0)
    have hApos : 0 < A t := zero_lt_one.trans_le hA₁
    have hd' : (0:ℝ) < (base t).d := hdt.1 ▸ had
    have hreg : Regular (base t).d (base t).w M := by
      refine ⟨hdt.1 ▸ hdLarge,sample_load_ge _,hstrict,hwt,?_⟩
      have he := (div_lt_iff₀ (sq_pos_of_pos had)).1 hwSmall
      convert he using 1
      exact congrArg (fun n : ℕ => endpointConstant r M*(n:ℝ)^2) hdt.1
    have htilt : -M ≤ (base t).u := by
      rw [hbt]
      exact neg_le_neg huSmall.le
    let D := Saddle.lowerConstant r 0*2^(r+2)
    have hD : 0 ≤ D := by unfold D; have := Saddle.lowerConstant_pos r 0; positivity
    have haxis : (r+2:ℝ)*(1+D*A t)*log (2*(((base t).d:ℝ)+1)) ≤ a t/2 := by
      have hl : log (2*(((base t).d:ℝ)+1)) ≤ 3*log (a t) := by
        rw [hdt.1]
        exact log_twice_succ_le ha2
      have hlin : 1+D*A t ≤ (1+D)*A t := by nlinarith only [hA₁]
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ (r+2:ℝ))) hl
        (log_nonneg (by linarith only [hd'] : 1 ≤ 2*(((base t).d:ℝ)+1))) (by positivity)
      have hw : (3*(r+2:ℝ)*(1+D)*(A t*log (a t)))/a t ≤ 1/2 :=
        hAxisSmall.le.trans_eq' (by ring)
      have hw' := (div_le_iff₀ had).mp hw
      exact hh.trans (by linarith only [hw'])
    have hmix : (2:ℝ)^(r+2)*(ε*R t)*2 ≤ a t/4 := by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCR hε.le) (by positivity : 0 ≤ (2:ℝ)^(r+2)))
        (by norm_num : (0:ℝ) ≤ 2)
      refine hh.trans_eq ?_
      unfold ε
      field_simp
      rfl
    have hl : (r+2:ℝ)*(1+Saddle.lowerConstant r 0*2^(r+2)*(base t).w 0/R t)*
        log (2*(((base t).d:ℝ)+1)) + 2^(r+2)*(ε*R t)*2 ≤ a t+1 := by
      rw [mul_div_assoc]
      change (r+2:ℝ)*(1+D*A t)*log (2*(((base t).d:ℝ)+1)) + _ ≤ _
      linarith only [haxis,hmix,had]
    obtain ⟨u,hu,z,hz⟩ := tilt_to_count hreg hRt hε hsmall (base t).z htilt hl hmt
    let s : Sample r := ⟨(base t).d,(base t).L,u,(x t).a+1,z⟩
    refine ⟨s,rfl,rfl,rfl,hu.1,hu.2,?_⟩
    change z.countMean = (((x t).a+1:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact hz
  let s (t : ℕ) : Sample r :=
    if h : ∃ s : Sample r, F t s then Classical.choose h else base t
  have hspec : ∀ᶠ t in atTop, F t (s t) := hfound.mono fun t ht => by
    unfold s
    rw [dite_eq_left ht]
    exact Classical.choose_spec ht
  have hsd : ∀ᶠ t in atTop, (s t).d = (x t).a ∧ (s t).n = (x t).a+1 ∧
      (s t).L = youngShifted (fun i => (x t).rows i.succ) := by
    filter_upwards [hspec,hdata] with t hs hd
    exact ⟨hs.1.trans hd.1,hs.2.2.1,hs.2.1.trans hd.2⟩
  have hws : ∀ᶠ t in atTop, (base t).w = (s t).w := hspec.mono fun t h => by
    funext i
    exact congrArg (fun L : Fin (r+2) → ℕ => (L i:ℝ)+1) h.2.1.symm
  have hsR : ∀ᶠ t in atTop, Scale (s t).w (R t) := by
    filter_upwards [hR,hws] with t ht he
    rwa [← he]
  have hslarge : Tendsto (fun t => (s t).w 0) atTop atTop :=
    hrow.congr' (hws.mono fun _ ht => congrFun ht 0)
  have hr : Regime s M :=
    ⟨hslarge,hspec.mono (fun _ ht => ht.2.2.2.1),
      hsd.mono (fun t ht => (sample_sorted (x t) (s t) ht.2.2).1)⟩
  have hsD : Tendsto (fun t => (s t).d) atTop atTop :=
    ha.congr' (hsd.mono fun _ ht => ht.1.symm)
  have hneg : ∀ᶠ t in atTop, (s t).u < 0 := by
    filter_upwards [hspec,hbase,hR] with t hs hb hRt
    have hAp : 0 < A t := div_pos ((base t).z.weight_pos 0) hRt.pos
    have hn : (base t).u < 0 := by
      rw [hb]
      exact neg_neg_of_pos (div_pos (x t).log_a_pos hAp)
    exact hs.2.2.2.2.1.trans_lt hn
  let L₀ := (2*Saddle.volumeConstant r M)⁻¹
  let L₁ := 1+Saddle.lowerConstant r M*2^(r+2)
  have hL₀ : 0 < L₀ := inv_pos.mpr (mul_pos (by norm_num) (Saddle.volumeConstant_pos r M))
  have hL₁ : 0 < L₁ := by unfold L₁; have := Saddle.lowerConstant_pos r M; positivity
  have hwidthBounds : ∀ᶠ t in atTop, L₀*A t ≤ width (s t).z.v 0 ∧ width (s t).z.v 0 ≤ L₁*A t := by
    filter_upwards [hr.regular,hsR,hws,hsd] with t ht hRt hw hd
    have h := ShiftSparse.width_head_bounds (s t).z hRt
      (sample_sorted (x t) (s t) hd.2.2).2.antitone ht.1 ht.2
    change (s t).w 0/R t/(2*Saddle.volumeConstant r M) ≤ width (s t).z.v 0 ∧
      ∀ i, width (s t).z.v i ≤ L₁*((s t).w 0/R t) at h
    rw [← hw] at h
    exact ⟨(by unfold L₀ A headScale; ring : L₀*A t =
      (base t).w 0/R t/(2*Saddle.volumeConstant r M)).trans_le h.1,h.2 0⟩
  have hwidth : Tendsto (fun t => width (s t).z.v 0*log (a t)/a t) atTop (𝓝 0) := by
    have hb := hA.const_mul L₁
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun t => div_nonneg
      (mul_nonneg ((s t).z.width_pos 0).le (x t).log_a_pos.le) (x t).a_pos.le) ?_ hb
    filter_upwards [hwidthBounds] with t ht
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.2 (x t).log_a_pos.le) (x t).a_pos.le
    exact hh.trans_eq (by ring)
  have hwidthD : Tendsto (fun t => width (s t).z.v 0*log ((s t).d:ℝ)/((s t).d:ℝ)) atTop (𝓝 0) :=
    hwidth.congr' (hsd.mono fun t ht => (congrArg
      (fun n : ℕ => width (s t).z.v 0*log (n:ℝ)/(n:ℝ)) ht.1).symm)
  have hspread : Tendsto (fun t => width (s t).z.v 0*(-(s t).u)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hlog.const_mul_atTop hL₀)
    filter_upwards [hwidthBounds,hspec,hbase,hR] with t hw hs hb hRt
    have hAp : 0 < A t := div_pos ((base t).z.weight_pos 0) hRt.pos
    have hTilt : log (a t)/A t ≤ -(s t).u := by
      have hu := hs.2.2.2.2.1
      rw [hb] at hu
      exact le_neg.mp hu
    have hh := mul_le_mul hw.1 hTilt (div_nonneg (x t).log_a_pos.le hAp.le) ((s t).z.width_pos 0).le
    have he : L₀*log (a t) = L₀*A t*(log (a t)/A t) := by field_simp
    exact he.trans_le hh
  have hroom := Saddle.eventually_headRoom (fun t => (s t).z) hsD
    (Saddle.headWidth_div_tendsto (fun t => (s t).z) hsD hwidthD) (2*M)
  have hcount : CountWindow s true := by
    refine ⟨fun _ => hneg,fun _ => ?_,fun _ => ?_⟩
    · exact Saddle.countPole_mul_sqrt_variance_tendsto (fun t => (s t).z) hM hslarge
        (hr.tilt.and hneg) hspread hroom
    · apply tendsto_const_nhds.congr'
      filter_upwards [hspec] with t ht
      rw [ht.2.2.2.2.2,sub_self,zero_div]
  have hPole : ∀ᶠ t in atTop, 1/a t ≤ -(s t).u := by
    filter_upwards [hA.eventually (gt_mem_nhds zero_lt_one), hlog.eventually_ge_atTop 1,
        hR,hspec,hbase] with t hAt hlt hRt hs hb
    have hAp : 0 < A t := div_pos ((base t).z.weight_pos 0) hRt.pos
    have h : A t*log (a t) ≤ a t :=
      ((div_le_iff₀ (x t).a_pos).1 hAt.le).trans_eq (one_mul _)
    have hAa := (le_mul_of_one_le_right hAp.le hlt).trans h
    have hTilt : log (a t)/A t ≤ -(s t).u := by
      have hu := hs.2.2.2.2.1
      rw [hb] at hu
      exact le_neg.mp hu
    exact ((div_le_div_of_nonneg_left zero_le_one hAp hAa).trans
      (div_le_div_of_nonneg_right hlt hAp.le)).trans hTilt
  have hwsSmall : ∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2 := by
    filter_upwards [hws,hsd,hrowSmall.eventually (gt_mem_nhds zero_lt_one)] with t hw hd hh
    rw [← hw]
    have he : (((s t).d:ℝ)^2) = (a t)^2 := congrArg (fun n : ℕ => (n:ℝ)^2) hd.1
    rw [he]
    exact ((div_le_iff₀ (sq_pos_of_pos (x t).a_pos)).1 hh.le).trans_eq (one_mul _)
  refine ⟨⟨s,M,hsd,hr,hcount,hwidth,hwsSmall,hPole,⟨K*L₁,mul_pos hK hL₁,?_⟩⟩⟩
  filter_upwards [hGain,hwidthBounds,hR] with t hg hw hRt
  have hAp : 0 < A t := div_pos ((base t).z.weight_pos 0) hRt.pos
  have hh := div_le_div_of_nonneg_left (x t).a_pos.le ((s t).z.width_pos 0) hw.2
  have he : a t/A t = L₁*(a t/(L₁*A t)) := by field_simp
  have h₂ := he.trans_le (mul_le_mul_of_nonneg_left hh hL₁.le)
  exact hg.trans ((mul_le_mul_of_nonneg_left h₂ hK.le).trans_eq (by ring))

end
end Foulkes.FixedScale.ShiftDense
