import Foulkes.FixedScale.Uncapped.LocalInput
import Foulkes.FixedScale.Uncapped.Overhead
import Foulkes.FixedScale.Uncapped.SaddleBounds
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators
open Filter Topology Real

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

def radialDegree {r : ℕ} (x : Configuration r) (j : ℕ) : ℕ := x.second-(j+1)

private theorem eventual_radial_domination {r : ℕ} (s : CaseSequence r) (j : ℕ → ℕ)
    (hn : ∀ n, (s n).Normal)
    (hj : ∀ᶠ n in atTop, j n < min (s n).b (s n).second)
    (hcap : ∀ᶠ n in atTop, (s n).a ≤ 3*(radialDegree (s n) (j n)+(s n).tail))
    (hdk : Tendsto (fun n ↦ ((radialDegree (s n) (j n) : ℕ) : ℝ)/(s n).k) atTop atTop) :
    ∀ᶠ n in atTop, let x := s n; let d := radialDegree x (j n)
      x.tail ≤ d ∧ x.a ≤ 6*d ∧ x.m ≤ 8*(d : ℝ) ∧ x.tailSize ≤ 9*d := by
  filter_upwards [hj,hcap,hdk.eventually_ge_atTop (r+1 : ℕ)] with n hj hcap hbig
  let x := s n
  let d := radialDegree x (j n)
  have hk : 0 < x.k := (by norm_num : (0 : ℝ) < 2).trans_le (hn n).2.1
  have hlarge : ((r+1 : ℕ) : ℝ)*x.k ≤ d := (le_div_iff₀ hk).1 hbig
  have ht : x.tail ≤ d := by
    have hlarge' : (r+1 : ℝ)*x.k ≤ d := by simpa only [Nat.cast_add,Nat.cast_one] using hlarge
    have hh := x.tail_le.trans hlarge'
    exact_mod_cast hh
  have ha : x.a ≤ 6*d := by change x.a ≤ 3*(d+x.tail) at hcap; omega
  have hb : x.b ≤ x.a+x.tail := by
    have hgap : x.b-x.a ≤ x.tail := (hn n).2.2.2
    have hab := x.a_le_b
    omega
  have hSec : x.second = d+(j n+1) := by
    have h := (lt_min_iff.mp hj).2
    change j n < x.second at h
    unfold d radialDegree
    omega
  have hJB : j n+1 ≤ x.b := (lt_min_iff.mp hj).1
  have hm₀ : x.second ≤ 8*d := by omega
  have hs : x.tailSize = x.second+x.tail := by
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
  change x.tail ≤ d ∧ x.a ≤ 6*d ∧ x.m ≤ 8*(d : ℝ) ∧ x.tailSize ≤ 9*d
  exact ⟨ht,ha,by exact_mod_cast hm₀,by omega⟩

private theorem eventual_centred_geometry {r : ℕ} (s : CaseSequence r) (j : ℕ → ℕ)
    (η : ℕ → Fin (r+1) → ℕ)
    (hη : ∀ n, Horizontal (fun i ↦ (s n).rows i.succ.succ) (η n) 2)
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hj : ∀ᶠ n in atTop, (s n).a ≤ j n ∧ j n < min (s n).b (s n).second)
    (hcap : ∀ᶠ n in atTop, (s n).a ≤ 3*(radialDegree (s n) (j n)+(s n).tail))
    (hdk : Tendsto (fun n ↦ ((radialDegree (s n) (j n) : ℕ) : ℝ)/(s n).k) atTop atTop) :
    Tendsto (fun n ↦ (s n).second-(j n+1)+1) atTop atTop ∧
    Tendsto (fun n ↦ extraLoads (s n) (j n) (η n) 0/((s n).tailSize : ℝ)^2) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ((s n).tailSize : ℝ) ≤ (extraLoads (s n) (j n) (η n) 0)^2) ∧
    (∀ i : Fin (r+1), Tendsto (fun n ↦ extraLoads (s n) (j n) (η n) 0/
      extraLoads (s n) (j n) (η n) i.succ) atTop atTop) ∧
    (∀ᶠ n in atTop, Nonempty (Spatial.Saddle (s n).tailSize (extraLoads (s n) (j n) (η n)) 0)) := by
  let d (n : ℕ) := radialDegree (s n) (j n)
  let B (n : ℕ) := (s n).tailSize
  let w (n : ℕ) := extraLoads (s n) (j n) (η n)
  have hdom := eventual_radial_domination s j hn (hj.mono (fun _ h ↦ h.2)) hcap hdk
  have hB : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [ha.eventually_ge_atTop a,hj] with n hn hj
    have hS : B n = (s n).second+(s n).tail := by
      unfold B
      rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
    have hJ := (lt_min_iff.mp hj.2).2
    exact hn.trans (by omega)
  have hD : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [ha.eventually_ge_atTop (6*a),hdom] with n hn hd
    have hh : (s n).a ≤ 6*d n := hd.2.1
    omega
  have hD₁ : Tendsto (fun n ↦ (s n).second-(j n+1)+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (d n)) hD
  have hB' : Tendsto (fun n ↦ (B n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hB
  have hRatio : Tendsto (fun n ↦ w n 0/(B n : ℝ)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun n ↦ 3/(B n : ℝ)) atTop (𝓝 0) := by
      simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero] using hB'.inv_tendsto_atTop.const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      ((extraLoads_pos (s n) (j n) (η n) 0).trans' zero_le_one) (sq_nonneg _)) ?_ hh
    filter_upwards [hB.eventually_ge_atTop 1] with n hn
    have hB₁ : (1 : ℝ) ≤ B n := by exact_mod_cast hn
    have hh : (s n).second ≤ B n := by
      unfold B
      rw [Configuration.tailSize,Fin.sum_univ_succ]
      exact Nat.le_add_right _ _
    have h₀ : (d n : ℝ) ≤ B n := by exact_mod_cast (show d n ≤ B n from (Nat.sub_le _ _).trans hh)
    have hW : w n 0 ≤ 3*B n := by
      change ((d n+2 : ℕ) : ℝ) ≤ 3*B n
      push_cast
      linarith only [h₀,hB₁]
    refine (div_le_div_of_nonneg_right hW (sq_nonneg _)).trans_eq ?_
    have hb := zero_lt_one.trans_le hB₁
    field_simp [hb.ne']
  have hBsq : ∀ᶠ n in atTop, (B n : ℝ) ≤ (w n 0)^2 := by
    filter_upwards [hdom,hD.eventually_ge_atTop 9] with n hn hd
    have hh : B n ≤ 9*d n := hn.2.2.2
    have hh' : (B n : ℝ) ≤ 9*d n := by exact_mod_cast hh
    have hd' : (9 : ℝ) ≤ d n := by exact_mod_cast hd
    have hW : w n 0 = ((d n : ℕ) : ℝ)+2 := by
      change ((d n+2 : ℕ) : ℝ) = _
      push_cast
      rfl
    rw [hW]
    nlinarith only [hh',hd',mul_nonneg (show 0 ≤ (d n : ℝ) by positivity) (sub_nonneg.mpr hd')]
  have hRatioOther (i : Fin (r+1)) : Tendsto (fun n ↦ w n 0/w n i.succ) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    let C : ℝ := (r+2 : ℕ)
    have hC : 0 < C := by unfold C; positivity
    filter_upwards [hdk.eventually_ge_atTop (C*M)] with n hn'
    have hk : 0 < (s n).k := (by norm_num : (0 : ℝ) < 2).trans_le (hn n).2.1
    have hW := extraLoads_tail_le (s n) (j n) (hη n) i
    have hW' : w n i.succ ≤ C*(s n).k := by
      have hk' : 1 ≤ (s n).k := (by norm_num : (1 : ℝ) ≤ 2).trans (hn n).2.1
      unfold C
      push_cast at hW ⊢
      nlinarith only [hW,hk',mul_nonneg (Nat.cast_nonneg r (α := ℝ)) (sub_nonneg.mpr hk')]
    have hPos : 0 < w n i.succ := zero_lt_one.trans_le (extraLoads_pos (s n) (j n) (η n) i.succ)
    have hHead : (d n : ℝ) ≤ w n 0 := by
      change (d n : ℝ) ≤ ((d n+2 : ℕ) : ℝ)
      exact_mod_cast (show d n ≤ d n+2 by omega)
    calc
      _ ≤ ((d n : ℝ)/(s n).k)/C := (le_div_iff₀ hC).2 (by simpa only [mul_comm M C] using hn')
      _ = (d n : ℝ)/(C*(s n).k) := by ring
      _ ≤ (d n : ℝ)/w n i.succ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hPos hW'
      _ ≤ _ := div_le_div_of_nonneg_right hHead hPos.le
  have hStrict : ∀ᶠ n in atTop, StrictAnti (w n) := by
    filter_upwards [hdk.eventually_ge_atTop ((r+3 : ℕ) : ℝ)] with n hh
    have hK := (hn n).2.1
    have hkd : ((r+3 : ℕ) : ℝ)*(s n).k ≤ d n :=
      (le_div_iff₀ ((by norm_num : (0 : ℝ) < 2).trans_le hK)).1 hh
    apply extraLoads_strictAnti (s n) (j n) (hη n)
    change (s n).k+(r+1 : ℕ) < ((d n+2 : ℕ) : ℝ)
    push_cast at *
    nlinarith only [hkd,hK,mul_nonneg (Nat.cast_nonneg r (α := ℝ)) (show 0 ≤ (s n).k-1 by linarith only [hK])]
  have hWidths : ∀ᶠ n in atTop, (∀ i, 0 < w n i) ∧ StrictAnti (w n) :=
    hStrict.mono (fun n ht ↦ ⟨fun i ↦ zero_lt_one.trans_le (extraLoads_pos (s n) (j n) (η n) i),ht⟩)
  have hS := Spatial.eventually_saddle hB hRatio hWidths 0
  exact ⟨hD₁,hRatio,hBsq,hRatioOther,hS.mono (fun n hn ↦ hn 0 (by simp))⟩

private theorem eventually_localLower_of_saddles {r : ℕ} (hLocal : LocalLowerInput r)
    (s : CaseSequence r) (j : ℕ → ℕ) (η : ℕ → Fin (r+1) → ℕ)
    (hD : Tendsto (fun n ↦ (s n).second-(j n+1)+1) atTop atTop)
    (hRatio : Tendsto (fun n ↦ extraLoads (s n) (j n) (η n) 0/((s n).tailSize : ℝ)^2) atTop (𝓝 0))
    (hPoly : ∀ᶠ n in atTop, ((s n).tailSize : ℝ) ≤ (extraLoads (s n) (j n) (η n) 0)^2)
    (hOther : ∀ i : Fin (r+1), Tendsto (fun n ↦ extraLoads (s n) (j n) (η n) 0/
      extraLoads (s n) (j n) (η n) i.succ) atTop atTop)
    (hS : ∀ᶠ n in atTop, Nonempty (Spatial.Saddle (s n).tailSize (extraLoads (s n) (j n) (η n)) 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∃ z : Spatial.Saddle (s n).tailSize (extraLoads (s n) (j n) (η n)) 0,
        exp (extraExponent (s n) (j n) (η n) z.v-C*log (s n).tailSize) ≤
          shiftTerm (s n) ((s n).second-(j n+1)+1) (η n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hS
  let ϕ (n : ℕ) := n+N
  have hϕ : Tendsto ϕ atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ _) tendsto_id
  let z (n : ℕ) := (hN (ϕ n) (Nat.le_add_left _ _)).some
  obtain ⟨C,hC,h⟩ := hLocal (s ∘ ϕ) (j ∘ ϕ) (η ∘ ϕ) z (hD.comp hϕ) (hRatio.comp hϕ)
    (hϕ.eventually hPoly) (fun i ↦ (hOther i).comp hϕ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨C,hC,eventually_atTop.mpr ⟨M+N,?_⟩⟩
  intro n hn
  have he : ϕ (n-N) = n := Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hn)
  have hh : M ≤ n-N := by omega
  have hPos := hM (n-N) hh
  change exp (extraExponent (s (ϕ (n-N))) (j (ϕ (n-N))) (η (ϕ (n-N))) (z (n-N)).v-
    C*log (s (ϕ (n-N))).tailSize) ≤
      shiftTerm (s (ϕ (n-N))) ((s (ϕ (n-N))).second-(j (ϕ (n-N))+1)+1) (η (ϕ (n-N))) at hPos
  have hEx : ∃ z' : Spatial.Saddle (s (ϕ (n-N))).tailSize
      (extraLoads (s (ϕ (n-N))) (j (ϕ (n-N))) (η (ϕ (n-N)))) 0,
      exp (extraExponent (s (ϕ (n-N))) (j (ϕ (n-N))) (η (ϕ (n-N))) z'.v-
        C*log (s (ϕ (n-N))).tailSize) ≤
      shiftTerm (s (ϕ (n-N))) ((s (ϕ (n-N))).second-(j (ϕ (n-N))+1)+1) (η (ϕ (n-N))) :=
    ⟨z (n-N),hPos⟩
  rwa [he] at hEx

/-- In the uncapped sequence regime the actual two-box term pays for
both exact cutoff errors at the chosen spatial saddle. -/
theorem extra_step_eventually {r : ℕ} (hLocal : LocalLowerInput r) (s : CaseSequence r) (j : ℕ → ℕ)
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hm : Tendsto (fun n ↦ (s n).m/((s n).a : ℝ)^2) atTop (𝓝 0))
    (hR : Tendsto (fun n ↦ (s n).scale/(s n).a) atTop (𝓝 0))
    (hH : Tendsto (fun n ↦ (s n).hScale/log (s n).a) atTop atTop)
    (hj : ∀ᶠ n in atTop, (s n).a ≤ j n ∧ j n < min (s n).b (s n).second)
    (hcap : ∀ᶠ n in atTop, (s n).a ≤ 3*(radialDegree (s n) (j n)+(s n).tail))
    (hdk : Tendsto (fun n ↦ ((radialDegree (s n) (j n) : ℕ) : ℝ)/(s n).k) atTop atTop) :
    ∀ᶠ n in atTop, StepEstimate (s n) (j n) := by
  let η (n : ℕ) := (configuration_horizontal_two_exists (hn n)).choose
  have hη (n : ℕ) : Horizontal (fun i ↦ (s n).rows i.succ.succ) (η n) 2 :=
    (configuration_horizontal_two_exists (hn n)).choose_spec
  obtain ⟨hD,hRatio,hBsq,hOther,hSaddle⟩ := eventual_centred_geometry s j η hη ha hn hj hcap hdk
  obtain ⟨K,hK,hL⟩ := eventually_localLower_of_saddles hLocal s j η hD hRatio hBsq hOther hSaddle
  obtain ⟨V,A,hV,hA,hGeometry⟩ := extra_saddle_geometry r
  have hDom := eventual_radial_domination s j hn (hj.mono (fun _ h ↦ h.2)) hcap hdk
  let t := r+1
  let Clog := log 16+2
  have hClog : 0 < Clog := by unfold Clog; linarith only [log_nonneg (show 1 ≤ (16 : ℝ) by norm_num)]
  let F := (2 : ℝ)^(2*t+1)*t.factorial*(4^(t+1)+2)
  let J := |log F|+4*(r+2 : ℕ)+2*(r+3 : ℕ)+K+1
  have hJ : 0 < J := by unfold J; positivity
  let E := volumeFactor t
  have hE : 0 < E := by unfold E volumeFactor; positivity
  let Cmin := min (1/(96*V)) (1/(8*E*V))
  have hCmin : 0 < Cmin := lt_min (by positivity) (by positivity)
  have ha' : Tendsto (fun n ↦ ((s n).a : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hLog := Real.tendsto_log_atTop.comp ha'
  have hlogA : Tendsto (fun n ↦ log (s n).a/((s n).a : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ha')
  have hLargeHead : ∀ᶠ n in atTop, (2 : ℝ)^(r+3) < extraLoads (s n) (j n) (η n) 0 := by
    filter_upwards [hD.eventually_ge_atTop (2^(r+3))] with n hh
    have hh' : (2 : ℝ)^(r+3) ≤ (((s n).second-(j n+1)+1 : ℕ) : ℝ) := by exact_mod_cast hh
    change (2 : ℝ)^(r+3) < (((s n).second-(j n+1)+2 : ℕ) : ℝ)
    push_cast at hh' ⊢
    linarith only [hh']
  have hLogBound : ∀ᶠ n in atTop, cutoffLog (s n) ≤ Clog*log (s n).a := by
    filter_upwards [Configuration.legal_eventually hm,hLog.eventually_ge_atTop 1] with n hlegal hlog
    let x := s n
    have hLg : 1 ≤ log x.a := hlog
    have hB : x.tailSize ≤ x.a^2 := by
      change x.tailSize+x.second ≤ x.a^2 at hlegal
      omega
    have hB' : ((x.tailSize : ℝ)+1) ≤ 2*(x.a : ℝ)^2 := by
      have h := (show (x.tailSize : ℝ) ≤ (x.a : ℝ)^2 by exact_mod_cast hB)
      have h₁ : (1 : ℝ) ≤ x.a := by exact_mod_cast (show 1 ≤ x.a by have := x.a_ge_two; omega)
      nlinarith only [h,one_le_pow₀ (n := 2) h₁]
    have hh : cutoffLog x ≤ log (16*(x.a : ℝ)^2) := by
      unfold cutoffLog
      apply log_le_log (by positivity)
      push_cast
      nlinarith only [hB']
    rw [log_mul (by norm_num : (16 : ℝ) ≠ 0) (pow_pos x.a_pos 2).ne',log_pow] at hh
    norm_num at hh
    change cutoffLog x ≤ Clog*log x.a
    unfold Clog
    nlinarith only [hh,mul_le_mul_of_nonneg_left hLg (log_nonneg (show 1 ≤ (16 : ℝ) by norm_num))]
  filter_upwards [hL,hDom,hj,hLargeHead,hLogBound,
    (tendsto_order.1 hR).2 Cmin hCmin,
    (tendsto_order.1 hlogA).2 (1/(16*J*Clog)) (by positivity),
    hH.eventually_ge_atTop (16*J*Clog*A),
    hdk.eventually_ge_atTop (16*Spatial.Saddle.lowerConstant r 0*(r+2 : ℕ))] with n hPos hdom hj hbig hlogB hsa hla hHh hsep'
  let x := s n
  let d := radialDegree x (j n)
  obtain ⟨z,hPos⟩ := hPos
  let v := z.v
  let α := -v 0
  let Q := Spatial.volume v
  let L := (r+3 : ℕ)*cutoffLog x
  have hα : 0 < α := neg_pos.mpr (z.neg 0)
  have hv : ∀ i, v i < 0 := z.neg
  have hhead (i) : v i ≤ v 0 := z.strict.antitone (Fin.zero_le i)
  have hm₁ : 1 ≤ x.m := (show (1 : ℝ) ≤ x.a by exact_mod_cast (show 1 ≤ x.a by have := x.a_ge_two; omega)).trans
    (hn n).1.le
  have hdom₁ : x.a ≤ 6*d := hdom.2.1
  have hdom₂ : x.m ≤ 8*(d : ℝ) := hdom.2.2.1
  have hW0 : extraLoads x (j n) (η n) 0 = (d : ℝ)+2 := by
    change ((d+2 : ℕ) : ℝ) = _
    norm_cast
  have hm8 : x.m ≤ 8*extraLoads x (j n) (η n) 0 := by rw [hW0]; linarith only [hdom₂]
  obtain ⟨hQ,hHead,hα₁,hWidth,hLog⟩ := hGeometry x (j n) (η n) (hη n) hm₁ hm8 hbig z
  have hQsmall (c : ℝ) (hc : 0 ≤ c) (hC : Cmin ≤ 1/(c*V)) (hcV : 0 < c*V) :
      c*Q ≤ x.a := by
    have hsa' : x.scale/(x.a : ℝ) ≤ 1/(c*V) := hsa.le.trans hC
    have h := (div_le_iff₀ x.a_pos).1 hsa'
    have hh := mul_le_mul_of_nonneg_right h hcV.le
    have he : (1/(c*V))*(x.a : ℝ)*(c*V) = x.a := by
      rw [show (1/(c*V))*(x.a : ℝ)*(c*V) = (x.a : ℝ)*((1/(c*V))*(c*V)) by ring,
        div_mul_cancel₀ _ hcV.ne',mul_one]
    rw [he] at hh
    exact (mul_le_mul_of_nonneg_left hQ hc).trans (by nlinarith only [hh])
  have hQ₁ : 96*Q ≤ x.a := hQsmall 96 (by norm_num) (min_le_left _ _) (by positivity)
  have hQ₂ : (8*E)*Q ≤ x.a := hQsmall (8*E) (by positivity) (min_le_right _ _) (by positivity)
  have hSep (i : Fin (r+1)) : v i.succ ≤ 2*v 0 := by
    apply extra_saddle_tail_separation z hbig i
    let c := Spatial.Saddle.lowerConstant r 0
    have hc := Spatial.Saddle.lowerConstant_pos r 0
    have hk : 2 ≤ x.k := (hn n).2.1
    have hk₀ : 0 < x.k := (by norm_num : (0 : ℝ) < 2).trans_le hk
    have hh : 16*c*(r+2 : ℕ)*x.k ≤ d := (le_div_iff₀ hk₀).1 hsep'
    have hw := extraLoads_tail_le x (j n) (hη n) i
    have hw' : extraLoads x (j n) (η n) i.succ ≤ ((r+2 : ℕ) : ℝ)*x.k := by
      push_cast at hw ⊢
      nlinarith only [hw,hk,mul_nonneg (Nat.cast_nonneg r (α := ℝ)) (show 0 ≤ x.k-1 by linarith only [hk])]
    rw [hW0]
    have hh' := mul_le_mul_of_nonneg_left hw' hc.le
    have ha' : (x.a : ℝ) ≤ 6*d := by exact_mod_cast hdom₁
    nlinarith only [hh,hh',hQ₁,ha']
  have hW₀ : 1 ≤ α*Spatial.width v 0 := Spatial.width_lower hv 0
  have hAlog : 16*J*Clog*log x.a ≤ x.a := by
    have hh := (div_lt_iff₀ x.a_pos).1 hla
    have h := mul_le_mul_of_nonneg_right hh.le (show 0 ≤ 16*J*Clog by positivity)
    rw [show (1/(16*J*Clog))*(x.a : ℝ)*(16*J*Clog) = x.a by
      field_simp [(show 0 < 16*J*Clog by positivity).ne']] at h
    nlinarith only [h]
  have hHlog : 16*J*Clog*A*log x.a ≤ x.hScale :=
    (le_div_iff₀ x.log_a_pos).1 hHh
  have hHW : 8*J*cutoffLog x*Spatial.width v 0 ≤ x.a := by
    have hlog : cutoffLog x ≤ Clog*log x.a := hlogB
    have hM₀ : 0 < x.m := zero_lt_one.trans_le hm₁
    have hM := x.scale_pos
    have hHlog' : 16*J*Clog*A*log x.a*x.m ≤ (x.a : ℝ)*x.scale := by
      rw [x.hScale_eq] at hHlog
      exact (le_div_iff₀ hM₀).1 hHlog
    have hh : 16*J*Clog*log x.a*(A*x.m/x.scale) ≤ x.a := by
      have he : 16*J*Clog*log x.a*(A*x.m/x.scale) = (16*J*Clog*A*log x.a*x.m)/x.scale := by ring
      rw [he]
      exact (div_le_iff₀ hM).2 hHlog'
    have hWidth₀ : 0 ≤ Spatial.width v 0 := zero_le_one.trans (Spatial.width_ge hv 0)
    calc
      _ ≤ (8*J*(Clog*log x.a))*(1+A*x.m/x.scale) := by gcongr
      _ ≤ _ := by nlinarith only [hAlog,hh]
  have hLogGain : 8*J*cutoffLog x ≤ α*x.a := by
    have hh := mul_le_mul_of_nonneg_left hHW hα.le
    have hnonneg : 0 ≤ 8*J*cutoffLog x := by
      refine mul_nonneg (by positivity) (log_nonneg ?_)
      have hB : (1 : ℝ) ≤ (x.tailSize+1 : ℕ) := by exact_mod_cast Nat.succ_pos x.tailSize
      linarith only [hB]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hW₀ hnonneg]
  have hBlog₁ : 1 ≤ cutoffLog x := by
    unfold cutoffLog
    apply (le_log_iff_exp_le (by positivity)).2
    have hB : (1 : ℝ) ≤ (x.tailSize+1 : ℕ) := by exact_mod_cast Nat.succ_pos x.tailSize
    exact Real.exp_one_lt_three.le.trans (by linarith only [hB])
  have hBpos : (0 : ℝ) < x.tailSize := by
    have hsa : x.a ≤ j n := hj.1
    have hs : j n < x.second := (lt_min_iff.mp hj.2).2
    have hh : x.tailSize = x.second+x.tail := by rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
    exact_mod_cast (show 0 < x.tailSize by omega)
  have hBLog : log (x.tailSize : ℝ) ≤ cutoffLog x := by
    unfold cutoffLog
    push_cast
    exact log_le_log hBpos (by linarith only [hBpos])
  let cost := K*cutoffLog x
  have hLow : exp (extraExponent x (j n) (η n) v-cost) ≤
      shiftTerm x ((x.second-(j n+1))+1) (η n) :=
    (exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hBLog hK) _)).trans hPos
  have hLoss := cutoffLoss_le (x := x) (L := L) (j n) hv hhead hα₁ hWidth
  have hCostBound : cost+cutoffLoss x (j n) v L ≤ J*cutoffLog x+E*α*Q := by
    change cutoffLoss x (j n) v L ≤ log F+4*(r+2 : ℕ)*cutoffLog x+E*α*Q+2*L at hLoss
    have hF := (le_abs_self (log F)).trans
      (le_mul_of_one_le_right (abs_nonneg _) hBlog₁)
    unfold J L cost
    nlinarith only [hLoss,hF,hBlog₁]
  have hgain : cost+cutoffLoss x (j n) v L ≤ cutoffSaving x v := by
    refine hCostBound.trans ?_
    change J*cutoffLog x+E*α*Q ≤ (α/4)*x.a
    nlinarith only [hLogGain,mul_le_mul_of_nonneg_left hQ₂ hα.le]
  obtain ⟨p⟩ := extraTerm_of_local x (j n) hj.1 (lt_min_iff.mp hj.2).2 (hη n) hv hhead hSep hLog hLow hgain
  exact StepEstimate.extra p

end
end Foulkes.FixedScale.Uncapped
