import Foulkes.FixedScale.Diagonal.Marked
import Foulkes.FixedScale.LargeBox.Rows

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r} {A C T Θ δ ε : ℝ}

def edgeMoment (z : Saddle x n d) (i j : Fin (r+3)) :=
  z.edgeSum i j / (atomScale r x.a i * atomScale r x.a j * markRadius z (markOf i) * x.a)

theorem edgeMoment_eq (z : Saddle x n d) (i j : Fin (r+3)) :
    edgeMoment z i j = (boseSum z i j 1 1 0 (atomScale r x.a j)⁻¹ (z.quotientRadius i j) /
      markRadius z (markOf i)) / x.a := by
  unfold edgeMoment
  rw [edge_boseSum]
  have ha : 0 < x.a := by have := x.a_ge_two; omega
  have hi := (atomScale_pos ha i).ne'
  have hj := (atomScale_pos ha j).ne'
  field_simp

theorem dense_weight_lower (ha : r+3 ≤ x.a) (hε : 0 < ε) (hm : ε*x.a*x.b ≤ x.m) :
    ε*(x.a:ℝ)^2/2 ≤ weight x (Fin.succ 0) := by
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x.a_le_b : (x.a:ℝ) ≤ x.b)
    (mul_nonneg hε.le x.a_pos.le)
  have h₂ := half_le_weight x ha (Fin.succ 0)
  change (x.m+1)/2 ≤ _ at h₂
  linarith only [h₁,h₂,hm]

theorem rowWeight_bound (z : Saddle x n d) (h : z.Regular A)
    (ha : r+3 ≤ x.a) (hε : 0 < ε) (hm : ε*x.a*x.b ≤ x.m) (k : Fin (r+3)) :
    (x.a:ℝ)*atomScale r x.a k*markRadius z (markOf k) ≤ max (2/ε) (2*A)*weight x k := by
  let L := max (2/ε) (2*A)
  have hA := zero_lt_one.trans_le h.one
  have hwt := dense_weight_lower ha hε hm
  have hzero := hwt.trans (weight_sorted x (Fin.zero_le _))
  have hbig {w : ℝ} (hw : ε*(x.a:ℝ)^2/2 ≤ w) :
      (x.a:ℝ)^2 ≤ L*w := by
    have hw' : 0 ≤ w := (by positivity : 0 ≤ ε*(x.a:ℝ)^2/2).trans hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (2/ε) (2*A)) hw')
    rw [div_mul_eq_mul_div,le_div_iff₀ hε]
    linarith only [hw]
  cases k using Fin.cases with
  | zero => simpa [markOf,atomScale,markRadius,pow_two] using hbig hzero
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      change (x.a:ℝ)*x.a*1 ≤ L * weight x (Fin.succ 0)
      simpa only [mul_one,pow_two] using hbig hwt
    | succ k =>
      change (x.a:ℝ)*1*exp (z.v k.succ.succ) ≤ L*weight x k.succ.succ
      rw [mul_one]
      have hs := z.space_upper h.one h.count k.succ
      have hmt := z.mass_time_length k.succ
      change (n:ℝ)*z.odds k.succ*z.length k.succ.succ = _ at hmt
      have ho : (n:ℝ)*z.odds k.succ ≤ weight x k.succ.succ :=
        (le_mul_of_one_le_right (mul_nonneg z.n_pos.le (z.odds_pos _).le) (z.length_ge _)).trans_eq hmt
      calc
        _ ≤ (n:ℝ)*exp (z.v k.succ.succ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z.hn) (exp_pos _).le
        _ ≤ (n:ℝ)*(2*A*z.odds k.succ) := mul_le_mul_of_nonneg_left hs z.n_pos.le
        _ ≤ (2*A)*weight x k.succ.succ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left ho (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right (2/ε) (2*A)) (weight_pos _ _).le

theorem atomScale_length (z : Saddle x n d) (hC : 0 < C)
    (hn : (n:ℝ) ≤ C*x.a) (ha : r+3 ≤ x.a) (hε : 0 < ε) (hm : ε*x.a*x.b ≤ x.m)
    (k : Fin (r+3)) : atomScale r x.a k ≤ max 1 (2*C/ε)*z.length k := by
  let M := max 1 (2*C/ε)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hwt := dense_weight_lower ha hε hm
  have hzero := hwt.trans (weight_sorted x (Fin.zero_le _))
  have hbig {k : Fin (r+3)} (hw : ε*(x.a:ℝ)^2/2 ≤ weight x k) :
      (x.a:ℝ) ≤ M*z.length k := by
    have h := (mul_le_mul_of_nonneg_left hn x.a_pos.le)
    have hl : (x.a:ℝ) ≤ (2*C/ε)*(weight x k/n) := by
      rw [div_mul_div_comm,le_div_iff₀ (mul_pos hε z.n_pos)]
      have h' := mul_le_mul_of_nonneg_left h hε.le
      have hu := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*C by positivity)
      linarith only [h',hu]
    apply hl.trans
    exact mul_le_mul (le_max_right 1 (2*C/ε))
      (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num))
      (div_nonneg (weight_pos _ _).le z.n_pos.le) hM.le
  cases k using Fin.cases with
  | zero => exact hbig hzero
  | succ k =>
    cases k using Fin.cases with
    | zero => exact hbig hwt
    | succ k =>
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (z.length_ge _)

theorem edgeMoment_lower (z : Saddle x n d) (h : z.Regular A) (hC : 0 < C)
    (hn : (n:ℝ) ≤ C*x.a) (ha : r+3 ≤ x.a) (hε : 0 < ε) (hm : ε*x.a*x.b ≤ x.m)
    {i j : Fin (r+3)} (hij : i < j) :
    (32*A*max (2/ε) (2*A)*max 1 (2*C/ε))⁻¹ ≤ edgeMoment z i j := by
  let L := max (2/ε) (2*A)
  let M := max 1 (2*C/ε)
  have hA := zero_lt_one.trans_le h.one
  have hL : 0 < L := lt_of_lt_of_le (by positivity : 0 < 2/ε) (le_max_left _ _)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hnat : 0 < x.a := by have := x.a_ge_two; omega
  have hrow := rowWeight_bound z h ha hε hm i
  have hlength := atomScale_length z hC hn ha hε hm j
  have hup := mul_le_mul hrow hlength (atomScale_pos hnat j).le
    (mul_nonneg hL.le (weight_pos _ _).le)
  have he := mul_le_mul_of_nonneg_left (z.edge_lower h hij) (mul_nonneg hL.le hM.le)
  unfold edgeMoment
  rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos (atomScale_pos hnat i) (atomScale_pos hnat j))
    (markRadius_pos z _)) x.a_pos),inv_mul_le_iff₀ (by positivity)]
  change _ ≤ 32*A*L*M * _
  linarith only [hup,he]

variable {s : CaseSequence r}

theorem edgeMoment_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    {i j : Fin (r+3)} (hij : i < j) :
    Tendsto (fun t => edgeMoment (src (s t)) i j-edgeMoment (tgt (s t)) i j) atTop (𝓝 0) := by
  let v (i : Fin (r+3)) := logRadius_vanish h hδ he hr i
  have hp : ∀ᶠ t in atTop, (src (s t)).quotientRadius i j ∈ Set.Icc (0:ℝ) 1 ∧
      (tgt (s t)).quotientRadius i j ∈ Set.Icc 0 1 :=
    Eventually.of_forall fun t =>
      ⟨⟨(exp_pos _).le,(src (s t)).quotient_le hij⟩,⟨(exp_pos _).le,(tgt (s t)).quotient_le hij⟩⟩
  have hBD : ∀ᶠ t in atTop, |(0:ℝ)+1*atomBump (markOf i) i| ≤ 2 ∧
      |(atomScale r (s t).a j)⁻¹+1*atomBump (markOf i) j| ≤ 2 := by
    filter_upwards with t
    have ha : 0 < (s t).a := by have := (s t).a_ge_two; omega
    have hj := atomScale_ge ha j
    have h₁ := inv_le_one_of_one_le₀ hj
    have h₂ := (inv_nonneg.mpr (zero_le_one.trans hj))
    simp only [one_mul,zero_add]
    refine ⟨(atomBump_abs_le _ _).trans (by norm_num), (abs_add_le _ _).trans ?_⟩
    rw [abs_of_nonneg h₂]
    linarith only [h₁,atomBump_abs_le (markOf i) j]
  have hlim := markedBose_vanish h hδ hC hb hr (displacement_vanish h hδ he hr) v hp
    (quotientRadius_vanish hij (v i) (v j)) i j (u:=1) (v:=1) (by norm_num) (by norm_num)
    (markOf i) (fun _ => 0) (fun t => (atomScale r (s t).a j)⁻¹) hBD ?_
  · refine hlim.congr (fun t => ?_)
    rw [edgeMoment_eq,edgeMoment_eq,sub_div]
  · intro t k hk d' α hzero
    have hi := markOf_eq_some hk
    unfold atomCoefficient
    simp [hi,hzero]

theorem edgeSum_ratio_limit (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (hC : 1 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (ha : ∀ᶠ t in atTop, r+3 ≤ (s t).a) (hε : 0 < ε)
    (hm : ∀ᶠ t in atTop, ε*(s t).a*(s t).b ≤ (s t).m)
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    {i j : Fin (r+3)} (hij : i < j) :
    Tendsto (fun t => (tgt (s t)).edgeSum i j/(src (s t)).edgeSum i j) atTop (𝓝 1) := by
  let K := 32*A*max (2/ε) (2*A)*max 1 (2*C/ε)
  have hA := zero_lt_one.trans_le h.exists.choose_spec.1.regular.one
  have hK : 0 < K := by unfold K; positivity
  have hd := edgeMoment_vanish h hδ (zero_le_one.trans hC) hb hr he hij
  have hlim : Tendsto (fun t => edgeMoment (tgt (s t)) i j / edgeMoment (src (s t)) i j-1)
      atTop (𝓝 0) := by
    have hup := hd.abs.const_mul K
    simp only [abs_zero,mul_zero] at hup
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [h,ha,hm] with t ht ha' hm'
    let z := src (s t)
    let y := tgt (s t)
    have hl : K⁻¹ ≤ edgeMoment z i j := edgeMoment_lower z ht.1.regular (zero_lt_one.trans_le hC)
      (le_mul_of_one_le_left (s t).a_pos.le hC) ha' hε hm' hij
    have hp := (inv_pos.mpr hK).trans_le hl
    change ‖edgeMoment y i j / edgeMoment z i j - 1‖ ≤ K*|edgeMoment z i j-edgeMoment y i j|
    rw [Real.norm_eq_abs,show edgeMoment y i j/edgeMoment z i j-1 =
      (edgeMoment y i j-edgeMoment z i j)/edgeMoment z i j by rw [sub_div,div_self hp.ne'],
      abs_div,abs_of_pos hp,abs_sub_comm (edgeMoment y i j)]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (inv_pos.mpr hK) hl).trans_eq ?_
    rw [div_inv_eq_mul,mul_comm]
  have hratio := hlim.add_const 1
  simp only [zero_add,sub_add_cancel] at hratio
  have hrad := (markRadius_ratio (fun k => logRadius_vanish h hδ he hr k) (markOf i)).inv₀ one_ne_zero
  have hp := hrad.mul hratio
  simp only [one_mul,inv_one,inv_div] at hp
  refine hp.congr (fun t => ?_)
  let z := src (s t)
  let y := tgt (s t)
  have ha' : 0 < (s t).a := by have := (s t).a_ge_two; omega
  have hw := ((weight_pos (s t) i).trans_le (z.edge_ge_load hij)).ne'
  have hs := (markRadius_pos z (markOf i)).ne'
  have ht := (markRadius_pos y (markOf i)).ne'
  have hsi := (atomScale_pos ha' i).ne'
  have hsj := (atomScale_pos ha' j).ne'
  change (markRadius y (markOf i)/markRadius z (markOf i)) *
    (edgeMoment y i j/edgeMoment z i j) = y.edgeSum i j/z.edgeSum i j
  unfold edgeMoment
  field_simp [(s t).a_pos.ne']

end
end Foulkes.FixedScale.Diagonal
