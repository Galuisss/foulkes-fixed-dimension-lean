import Foulkes.FixedScale.Diagonal.Marked
import Foulkes.FixedScale.LargeBox.Subsequence

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r} {A C T Θ δ : ℝ}

def hessianUnit (r a : ℕ) (i : Fin (r+3)) : ℝ := if i=0 then 1 else atomScale r a i
def hessianMul (i : Fin (r+3)) : ℝ := if i=0 then 0 else 1
def hessianAdd (i : Fin (r+3)) : ℝ := if i=0 then 1 else 0

def hessianBose (z : Saddle x n d) (i j : Fin (r+3)) : ℝ :=
  boseSum z i j (hessianMul i) (hessianMul j) (hessianAdd i) (hessianAdd j) 1

def hessianMoment (z : Saddle x n d) (i j : Fin (r+3)) : ℝ :=
  (hessianBose z i j / markRadius z (markOf (max i j))) / x.a

def hessianFactor (z : Saddle x n d) (i j : Fin (r+3)) : ℝ :=
  ((x.a:ℝ)*markRadius z (markOf (max i j))/2) *
    (hessianUnit r x.a i/z.sizes i) * (hessianUnit r x.a j/z.sizes j)

theorem hessianUnit_pos (ha : 0 < x.a) (i : Fin (r+3)) :
    0 < hessianUnit r x.a i := by
  unfold hessianUnit
  split
  · exact zero_lt_one
  · exact atomScale_pos ha i

theorem hessianFactor_pos (z : Saddle x n d) (i j : Fin (r+3)) : 0 < hessianFactor z i j := by
  have ha : 0 < x.a := by have := x.a_ge_two; omega
  unfold hessianFactor
  exact mul_pos (mul_pos (div_pos (mul_pos x.a_pos (markRadius_pos z _)) (by norm_num))
    (div_pos (hessianUnit_pos ha i) (z.sizes_pos i)))
    (div_pos (hessianUnit_pos ha j) (z.sizes_pos j))

theorem localPhase_single_eq (z : Saddle x n d) (α : InnerWeights (r+3) d) (i : Fin (r+3)) :
    z.localPhase α (Pi.single i 1) = (hessianUnit r x.a i / z.sizes i) *
      (hessianMul i * ((α.val i:ℝ)/atomScale r x.a i)+hessianAdd i) := by
  let v : Phases r := Pi.single i 1
  change affineColorLog α (z.scale v 0) (spatialPhase (z.scale v)) = _
  unfold affineColorLog
  rw [Fin.sum_univ_succ]
  simp only [spatialPhase,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add,z.scale_eval]
  cases i using Fin.cases with
  | zero =>
    simp [v,Fin.succ_ne_zero,hessianUnit,hessianMul,hessianAdd]
  | succ k =>
    have ha : 0 < x.a := by have := x.a_ge_two; omega
    have hσ := (atomScale_pos ha k.succ).ne'
    have hsize := (z.sizes_pos k.succ).ne'
    rw [sum_eq_single k]
    · simp [v,Fin.succ_ne_zero,hessianUnit,hessianMul,hessianAdd]
      field_simp
    · intro j _ hj
      have hne : j.succ ≠ k.succ := fun he => hj (Fin.succ_injective _ he)
      simp [v,hne]
    · simp

theorem matrix_eq_hessianMoment (z : Saddle x n d) (i j : Fin (r+3)) :
    z.matrix i j = hessianFactor z i j * hessianMoment z i j := by
  have hr := (markRadius_pos z (markOf (max i j))).ne'
  have hc : hessianFactor z i j * hessianMoment z i j =
      (hessianUnit r x.a i/z.sizes i) * (hessianUnit r x.a j/z.sizes j) / 2 *
        hessianBose z i j := by
    unfold hessianFactor hessianMoment
    field_simp [x.a_pos.ne']
  rw [hc,Saddle.matrix,LinearMap.BilinForm.toMatrix'_apply,z.bilinear_eval]
  unfold hessianBose boseSum
  rw [mul_sum]
  apply sum_congr rfl
  intro α _
  rw [localPhase_single_eq,localPhase_single_eq,atomCoefficient]
  simp only [boseKernel,boseDen,binaryCurvature,one_mul,mul_one,pow_two]
  ring

variable {s : CaseSequence r}

theorem hessianMoment_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    (i j : Fin (r+3)) :
    Tendsto (fun t => hessianMoment (src (s t)) i j-hessianMoment (tgt (s t)) i j) atTop (𝓝 0) := by
  let m := markOf (max i j)
  have hp : ∀ᶠ _t : ℕ in atTop, (1:ℝ) ∈ Set.Icc 0 1 ∧ (1:ℝ) ∈ Set.Icc 0 1 :=
    Eventually.of_forall fun _ => ⟨⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩⟩
  have hm (k : Fin (r+3)) : |hessianMul k| ≤ 1 := by unfold hessianMul; split <;> norm_num
  have hB (k : Fin (r+3)) : |hessianAdd k+hessianMul k*atomBump m k| ≤ 2 := by
    unfold hessianAdd hessianMul
    split <;> simp only [zero_mul,add_zero,one_mul,zero_add]
    · norm_num
    · exact (atomBump_abs_le _ _).trans (by norm_num)
  have ht := markedBose_vanish h hδ hC hb hr (displacement_vanish h hδ he hr)
    (fun k => logRadius_vanish h hδ he hr k) hp
    (show Tendsto (fun _t : ℕ => (1:ℝ)-1) atTop (𝓝 0) by
      simp only [sub_self]; exact tendsto_const_nhds)
    i j (hm i) (hm j) m (fun _ => hessianAdd i) (fun _ => hessianAdd j)
    (Eventually.of_forall fun _ => ⟨hB i,hB j⟩) ?_
  · simpa only [hessianMoment,hessianBose,sub_div] using ht
  · intro t k hk e α hz
    have hmax : max i j = k.succ.succ := markOf_eq_some hk
    rcases le_total i j with h|h
    · rw [max_eq_right h] at hmax
      subst j
      unfold atomCoefficient
      simp [hessianMul,hessianAdd,hz,Fin.succ_ne_zero]
    · rw [max_eq_left h] at hmax
      subst i
      unfold atomCoefficient
      simp [hessianMul,hessianAdd,hz,Fin.succ_ne_zero]

theorem hessianFactor_ratio (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (hv : ∀ k : Fin (r+3), Tendsto (fun t => (src (s t)).v k-(tgt (s t)).v k) atTop (𝓝 0))
    (i j : Fin (r+3)) :
    Tendsto (fun t => hessianFactor (src (s t)) i j/hessianFactor (tgt (s t)) i j) atTop (𝓝 1) := by
  have hh := (markRadius_ratio hv (markOf (max i j))).div
    ((sizeRatio_limit hr i).mul (sizeRatio_limit hr j)) (by norm_num)
  simp only [one_mul,div_one] at hh
  refine hh.congr (fun t => ?_)
  let z := src (s t)
  let y := tgt (s t)
  have ha : 0 < (s t).a := by have := (s t).a_ge_two; omega
  have hi := (hessianUnit_pos ha i).ne'
  have hj := (hessianUnit_pos ha j).ne'
  have hr := (markRadius_pos y (markOf (max i j))).ne'
  have hz₁ := (z.sizes_pos i).ne'
  have hz₂ := (z.sizes_pos j).ne'
  have hy₁ := (y.sizes_pos i).ne'
  have hy₂ := (y.sizes_pos j).ne'
  change (markRadius z (markOf (max i j))/markRadius y (markOf (max i j))) /
    ((z.sizes i/y.sizes i)*(z.sizes j/y.sizes j)) = hessianFactor z i j / hessianFactor y i j
  unfold hessianFactor
  field_simp [(s t).a_pos.ne']

end
end Foulkes.FixedScale.Diagonal
