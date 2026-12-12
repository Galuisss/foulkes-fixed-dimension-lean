import Foulkes.FixedScale.Spatial.Frozen

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}

open Diagonal Sample
def endProduct (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ) (v : Phases r) :=
  ∏ i ∈ B, ∏ j ∈ B, if i < j then pointRatio L v i j else 1

theorem Profile.end_edges (h : Profile s B L) (hr : Regime s M) (joint : Bool)
    (v : Phases r) :
    (∏ e ∈ edges r joint, if e.1 ∈ B then pointRatio L v e.1 e.2 else 1) =
      endProduct B L v := by
  have ht (i : Fin (r+2)) (hi : i ∈ B) : joint = true ∨ i ≠ 0 :=
    Or.inr fun he => h.no_zero hr (he ▸ hi)
  unfold edges Walls.pairs endProduct
  rw [prod_filter,prod_filter,Fintype.prod_prod_type]
  refine Eq.trans (b:=∏ i, if i ∈ B then ∏ j ∈ B, (if i < j then pointRatio L v i j else 1) else 1) ?_ (by rw [← prod_filter,filter_mem_eq_inter,univ_inter])
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ B
  · simp only [hi,ht i hi,ite_true]
    rw [← prod_filter,← prod_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hij => ⟨h.last hr hi hij.le,hij⟩,And.right⟩
  simp [hi]

theorem Profile.tail_product_limit (h : Profile s B L) (hr : Regime s M) (joint : Bool)
    (v : Phases r) :
    Tendsto (fun t => (s t).inversionWeylRatio joint (kept B ((s t).phi joint v))) atTop
      (𝓝 (endProduct B L v)) := by
  simp_rw [tail_prod,← h.end_edges hr joint]
  exact tendsto_finsetProd _ fun _ he => h.tailPair_limit hr joint v (edge_mem.mp he).1

theorem Profile.tail_product_bound (h : Profile s B L) (hr : Regime s M) (joint : Bool) :
    ∃ K > 0, ∀ᶠ t in atTop, ∀ φ, ‖(s t).inversionWeylRatio joint (kept B φ)‖ ≤ K := by
  have hh : ∀ᶠ t in atTop, ∀ i j, i < j → ∀ φ,
      ‖(s t).tailPair B φ i j‖ ≤ tailCost B L i j := by
    simp only [eventually_all]
    exact fun _ _ hij => h.tailPair_bound hr hij
  refine ⟨∏ e ∈ edges r joint,tailCost B L e.1 e.2,prod_pos fun e he =>
    add_pos zero_lt_one (div_pos (by norm_num) (sub_pos.mpr
      (h.endRatio_lt hr (edge_mem.mp he).1))),?_⟩
  filter_upwards [hh] with t ht φ
  rw [tail_prod,norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ he => ht _ _ (edge_mem.mp he).1 φ

theorem Profile.single_limit (h : Profile s B L) (hr : Regime s M) (joint : Bool)
    (v : Phases r) (i : Fin (r+2)) :
    Tendsto (fun t => (1-(s t).inversionPoint ((s t).phi joint v) i) /
      Complex.ofReal (1-(s t).inversionRadius i)) atTop (𝓝 1) := by
  by_cases hi : i ∈ B
  · have he := (Complex.continuous_ofReal.tendsto _).comp (h.radius_zero hr hi)
    have hc := (show Continuous chord by unfold chord;fun_prop).tendsto (tailPhase L v i)
    have ht := he.mul (hc.comp (h.phi_limit joint hr v hi))
    have hu := ((tendsto_const_nhds (x:=(1:ℂ))).sub ht).div
      ((tendsto_const_nhds (x:=(1:ℂ))).sub he) (by simp)
    simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul,sub_zero,div_one,
      inversionPoint,inversionRadius,Complex.ofReal_sub,Complex.ofReal_one,chord] using! hu
  rw [← tendsto_sub_nhds_zero_iff]
  have ht := (h.scaled_phi_zero joint hr v hi).abs.const_mul 2
  rw [abs_zero,mul_zero] at ht
  refine squeeze_zero_norm (fun t => ?_) ht
  let x := s t
  let y := exp (x.z.v i)
  let a := x.phi joint v i
  have hs : 0 < 1-y := slack_pos x.z.neg i
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  change ‖(1-(y:ℂ)*chord a)/Complex.ofReal (1-y) - 1‖ ≤ 2*|width x.z.v i*a|
  rw [div_sub_one hn,show 1-(y:ℂ)*chord a-Complex.ofReal (1-y) =
      -(y:ℂ)*(chord a-1) by push_cast;ring,
    norm_div,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs,
    abs_of_pos hs,abs_of_pos (show 0 < y from exp_pos _),abs_mul,abs_of_pos (x.z.width_pos _)]
  refine (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (x.z.neg i).le)).trans (chord_bound _)) hs.le).trans_eq ?_
  unfold width y;ring

theorem Profile.singletons_limit (h : Profile s B L) (hr : Regime s M) (joint : Bool)
    (v : Phases r) : Tendsto (fun t =>
      (s t).inversionSingletonRatio joint ((s t).phi joint v)) atTop (𝓝 1) := by
  cases joint
  · simp [inversionSingletonRatio,inversionSingletons]
  simp only [inversionSingletonRatio,inversionSingletons,ite_true,Complex.ofReal_prod,
    ← prod_div_distrib]
  simpa using tendsto_finsetProd univ fun i _ => h.single_limit hr true v i

end
end Foulkes.FixedScale.Spatial
