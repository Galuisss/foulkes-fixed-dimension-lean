import Foulkes.Transition.Box.Fourier
import Foulkes.FixedScale.LargeBox.Scale

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real LargeBox Filter Topology
noncomputable section

variable {r d : ℕ}

def pressureQuadratic (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) :=
  ∑ α ∈ S, binaryCurvature (affineColorLog α u v)*(affineColorLog α ψ φ)^2

theorem affine_scale (α : Atom r d) (ψ t : ℝ) (φ : Fin (r+3) → ℝ) :
    affineColorLog α (t*ψ) (fun i => t*φ i) = t*affineColorLog α ψ φ := by
  simp only [affineColorLog,mul_add,mul_sum,mul_left_comm t]

theorem scaled_loss_le {S : Finset (Atom r d)} {u : ℝ} {v : Fin (r+3) → ℝ}
    (hp : ∀ α ∈ S, atomRadius u v α < 1) (ψ t : ℝ) (φ : Fin (r+3) → ℝ) :
    loss S (atomRadius u v) (t*ψ) (fun i => t*φ i) ≤
      t^2*pressureQuadratic S u v ψ φ := by
  unfold loss pressureQuadratic
  rw [mul_sum]
  apply sum_le_sum
  intro α hα
  have hp' : 0 < 1-atomRadius u v α := sub_pos.mpr (hp α hα)
  have hp₀ : 0 ≤ atomRadius u v α := (exp_pos _).le
  have hcv : atomRadius u v α ≤ binaryCurvature (affineColorLog α u v) := by
    exact le_div_self hp₀ (sq_pos_of_pos hp') (pow_le_one₀ hp'.le (sub_le_self _ hp₀))
  have hcos : deficit (t*affineColorLog α ψ φ) ≤ (t*affineColorLog α ψ φ)^2 := by
    unfold deficit
    linarith only [one_sub_sq_div_two_le_cos (x:=t*affineColorLog α ψ φ),
      sq_nonneg (t*affineColorLog α ψ φ)]
  rw [weightedDeficit,affine_scale]
  exact (mul_le_mul hcv hcos (deficit_nonneg _) (hp₀.trans hcv)).trans_eq (by ring)

theorem affine_along (α : Atom r d) (u ψ : ℝ) (v φ : Fin (r+3) → ℝ) (t : ℝ) :
    affineColorLog α (u+t*ψ) (fun i => v i+t*φ i) =
      affineColorLog α u v+t*affineColorLog α ψ φ := by
  simp only [affineColorLog,mul_add,sum_add_distrib,mul_sum,mul_left_comm t]
  ring

/-- The quadratic form is the second directional derivative of the actual pressure. -/
theorem pressure_hasSecondDeriv {S : Finset (Atom r d)} {u ψ : ℝ} {v φ : Fin (r+3) → ℝ}
    (h : ∀ α ∈ S, affineColorLog α u v < 0) :
    HasDerivAt (fun t : ℝ => deriv
      (fun s : ℝ => logPressure S (u+s*ψ) (fun i => v i+s*φ i)) t)
      (pressureQuadratic S u v ψ φ) 0 := by
  let a (α : Atom r d) := affineColorLog α u v
  let b (α : Atom r d) := affineColorLog α ψ φ
  let f (t : ℝ) := logPressure S (u+t*ψ) (fun i => v i+t*φ i)
  let F (t : ℝ) := ∑ α ∈ S, binaryDensity (a α+t*b α)*b α
  have ha (α : Atom r d) (hα : α ∈ S) :
      ∀ᶠ t : ℝ in 𝓝 0, a α+t*b α < 0 := by
    have ht : Continuous (fun t : ℝ => a α+t*b α) := by fun_prop
    exact ht.continuousAt.eventually_lt_const (by simpa [a] using h α hα)
  have hh : ∀ᶠ t : ℝ in 𝓝 0, ∀ α ∈ S, a α+t*b α < 0 :=
    (Filter.eventually_all_finset S).mpr ha
  have hlin (α : Atom r d) (t : ℝ) :
      HasDerivAt (fun y : ℝ => a α+y*b α) (b α) t := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (b α)).const_add (a α))
  have heq : deriv f =ᶠ[𝓝 0] F := by
    filter_upwards [hh] with t ht
    have hd : HasDerivAt f (F t) t := by
      unfold f F logPressure
      simp_rw [affine_along]
      apply HasDerivAt.fun_sum
      intro α hα
      change HasDerivAt (fun s : ℝ => binaryPotential (a α+s*b α)) _ t
      have hd := (hasDerivAt_binaryPotential (ht α hα)).comp t (hlin α t)
      exact hd
    exact hd.deriv
  have hF : HasDerivAt F (pressureQuadratic S u v ψ φ) 0 := by
    unfold F pressureQuadratic
    apply HasDerivAt.fun_sum
    intro α hα
    have ht : a α+(0:ℝ)*b α < 0 := by simpa [a] using h α hα
    have hd := ((hasDerivAt_binaryDensity ht).comp 0 (hlin α 0)).mul_const (b α)
    simp only [zero_mul,add_zero] at hd
    simpa only [Function.comp_apply,pow_two,mul_assoc] using hd
  exact hF.congr_of_eventuallyEq heq

namespace Rectangle
variable (B : Rectangle r d) {S : Finset (Atom r d)} {u T C κ R K : ℝ}
    {v φ : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ} {ψ : ℝ}

def diagonal (e : Fin (r+2) → ℝ) (ψ : ℝ) (φ : Fin (r+3) → ℝ) :=
  ψ^2+∑ i, e i*((B.width i:ℝ)*φ i.succ)^2

theorem small_phase (ψ : ℝ) (φ : Fin (r+3) → ℝ) :
    ∃ t : ℝ, 0 < t ∧ |t*ψ| ≤ 1 ∧ ∀ i : Fin (r+2), (B.width i:ℝ)*|t*φ i.succ| ≤ 1 := by
  let P := ∑ i : Fin (r+2), (B.width i:ℝ)*|φ i.succ|
  have hP : 0 ≤ P := sum_nonneg fun _ _ => by positivity
  let t := (1+|ψ|+P)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t*(1+|ψ|+P) = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨t,ht,?_,?_⟩
  · rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hP] : |ψ| ≤ 1+|ψ|+P) ht.le).trans_eq he
  · intro i
    have hi : (B.width i:ℝ)*|φ i.succ| ≤ P :=
      single_le_sum (f:=fun j : Fin (r+2) => (B.width j:ℝ)*|φ j.succ|)
        (fun _ _ => by positivity) (mem_univ i)
    rw [abs_mul,abs_of_pos ht,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hi,abs_nonneg ψ] :
      (B.width i:ℝ)*|φ i.succ| ≤ 1+|ψ|+P) ht.le).trans_eq he

theorem scaled_phaseSize {t : ℝ} (hs : ∀ i : Fin (r+2), (B.width i:ℝ)*|t*φ i.succ| ≤ 1) :
    B.phaseSize (t*ψ) (fun i => t*φ i) e = t^2*B.diagonal e ψ φ := by
  rw [phaseSize,diagonal,mul_add,mul_sum,mul_pow t ψ]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [min_eq_right (hs i),mul_pow _ |t*φ i.succ|,sq_abs]
  ring

theorem count_spatial_hessian_lower (hS : B.Coverage S) (h : B.Radii u v e T C κ)
    (hK : 0 < K) (hR : R ≤ K*(∏ i, (B.width i:ℝ)))
    (hp : ∀ α ∈ S, atomRadius u v α < 1) (hφ : φ 0 = 0) :
    (B.floorMass T C κ/K) * (R*B.diagonal e ψ φ) ≤
      phaseBound r * pressureQuadratic S u v ψ φ := by
  obtain ⟨t,ht,hψ,hs⟩ := B.small_phase ψ φ
  have hπ : (1:ℝ) ≤ π := by linarith only [pi_gt_three]
  have hvπ (i : Fin (r+2)) : |t*φ i.succ| ≤ π := by
    have hWi : (1:ℝ) ≤ B.width i := by exact_mod_cast Nat.succ_le_of_lt (B.width_pos i)
    exact (le_mul_of_one_le_left (abs_nonneg _) hWi).trans ((hs i).trans hπ)
  have hp' (α : Atom r d) (_ : α ∈ S) : 0 ≤ atomRadius u v α := (exp_pos _).le
  have hf := (B.floorMass_pos T C κ).le
  have hlo := B.box_loss (t*ψ) (fun i => t*φ i) hS (B.radii_weights h) hf
    (fun i => (h.odds_pos i).le) hp' (by simp [hφ]) hvπ (hψ.trans hπ)
  rw [B.scaled_phaseSize hs] at hlo
  have hh := hlo.trans (mul_le_mul_of_nonneg_left (scaled_loss_le hp ψ t φ) phaseBound_pos.le)
  have hpos : 0 ≤ B.diagonal e ψ φ :=
    add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (h.odds_pos i).le (sq_nonneg _))
  have hcard : R ≤ K*(Fintype.card B.Grid:ℝ) := by rwa [B.card_grid,Nat.cast_prod]
  have hmult := mul_le_mul_of_nonneg_right ((div_le_iff₀ hK).mpr
    (hcard.trans_eq (mul_comm _ _))) (mul_nonneg hf hpos)
  have hco : (B.floorMass T C κ/K)*(R*B.diagonal e ψ φ) ≤
      ((Fintype.card B.Grid:ℝ)*B.floorMass T C κ)*B.diagonal e ψ φ := by
    refine le_of_eq_of_le ?_ (hmult.trans_eq (by ring))
    field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  exact (mul_le_mul_of_nonneg_left hco (sq_nonneg t)).trans
    (by simpa only [mul_assoc,mul_left_comm (t^2),mul_comm (t^2)] using hh)

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
