import Foulkes.FixedScale.Poisson.Factors

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {i j : Fin (r+3)} {A : ℝ}

def tailBound (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) (i j : Fin (r+3)) :=
  1 + 4/(1-tailRatio B L i j)

theorem TailProfile.bound_ge (h : TailProfile s B L) (hij : i < j) : 1 ≤ tailBound B L i j :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_pos.mpr (h.tailRatio_lt hij)).le)

theorem TailProfile.frozen_bound (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hz : ∀ᶠ t in atTop, (Z t).Regular A)
    (hij : i < j) :
    ∀ᶠ t in atTop, ∀ v, ‖(Z t).frozenPair B v i j‖ ≤ tailBound B L i j := by
  by_cases hj : j ∈ B
  · have hu := h.tailRatio_lt hij
    filter_upwards [(h.ratio_limit ha hz hj i).eventually
      (ge_mem_nhds (show tailRatio B L i j < (1+tailRatio B L i j)/2 by linarith))] with t ht
    intro v
    have hl : 0 < (Z t).quotientRadius i j := exp_pos _
    have hq : (Z t).quotientRadius i j < 1 := lt_of_le_of_lt ht (by linarith)
    rw [frozenPair,norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hq)]
    have hm : ‖chord (retained B v i) - (Z t).quotientRadius i j*chord (retained B v j)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_chord,norm_mul,norm_chord,Complex.norm_real,norm_eq_abs,abs_of_pos hl]
      linarith
    unfold tailBound
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [div_le_div_iff₀ (sub_pos.mpr hq) (sub_pos.mpr hu)]
    linarith only [ht,mul_le_mul_of_nonneg_right hm (sub_pos.mpr hu).le]
  · have hi : i ∉ B := fun hi => hj (h.last hi hij.le)
    filter_upwards [hz] with t ht
    intro v
    rw [(Z t).pair_one ht v hij hi hj,norm_one]
    exact h.bound_ge hij

def frozenBound (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) :=
  ∏ i, ∏ j ∈ Ioi i, tailBound B L i j

theorem TailProfile.bound_pos (h : TailProfile s B L) : 0 < frozenBound B L :=
  prod_pos fun _ _ => prod_pos fun _ hj => zero_lt_one.trans_le (h.bound_ge (mem_Ioi.mp hj))

theorem TailProfile.weyl_bound (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hz : ∀ᶠ t in atTop, (Z t).Regular A) :
    ∀ᶠ t in atTop, ∀ v, ‖(Z t).weyl (retained B v) / (Z t).leading‖ ≤ frozenBound B L := by
  have hh : ∀ᶠ t in atTop, ∀ i j, i < j →
      ∀ v, ‖(Z t).frozenPair B v i j‖ ≤ tailBound B L i j := by
    simp only [eventually_all]
    exact fun _ _ hij => h.frozen_bound ha hz hij
  filter_upwards [hh] with t ht
  intro v
  rw [(Z t).frozenFactor,norm_prod,frozenBound]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ht i j (mem_Ioi.mp hj) v

def frozenLimit (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) (v : Phases r) :=
  ∏ i, ∏ j ∈ Ioi i, rootLimit B L v i j

theorem TailProfile.weyl_limit (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hz : ∀ᶠ t in atTop, (Z t).Regular A)
    (v : Phases r) :
    Tendsto (fun t => (Z t).weyl (retained B ((Z t).scale v)) / (Z t).leading)
      atTop (𝓝 (frozenLimit B L v)) := by
  simp_rw [frozenFactor]
  exact tendsto_finsetProd univ fun _ _ => tendsto_finsetProd (Ioi _) fun _ hj =>
    h.frozen_limit ha hz v (mem_Ioi.mp hj)

end
end Foulkes.FixedScale.LargeBox
