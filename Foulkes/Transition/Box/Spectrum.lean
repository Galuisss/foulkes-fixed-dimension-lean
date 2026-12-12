import Foulkes.Transition.Box.Hessian
import Foulkes.Transition.Box.Moments

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real LargeBox
noncomputable section

variable {r d : ℕ}

theorem curvature_of_pole {u δ : ℝ} {v : Fin (r+3) → ℝ} (α : Atom r d)
    (hδ : 0 < δ) (hα : atomRadius u v α ≤ 1-δ) :
    binaryCurvature (affineColorLog α u v) ≤ atomRadius u v α / δ^2 := by
  have hp : δ ≤ 1-atomRadius u v α := by linarith only [hα]
  exact div_le_div_of_nonneg_left (exp_pos _).le (sq_pos_of_pos hδ)
    (pow_le_pow_left₀ hδ.le hp 2)

theorem prod_single_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ → ℝ) (hf : ∀ i, f i 0 = 1) (i : ι) (k : ℕ) :
    (∏ j, f j ((Pi.single i k : ι → ℕ) j)) = f i k := by
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj,hf]
  · simp

namespace Rectangle
variable (B : Rectangle r d) {S : Finset (Atom r d)} {u c U δ R T C κ K : ℝ}
    {v φ : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ} {ψ : ℝ}

def volume : ℝ := ∏ i, (B.width i:ℝ)

theorem volume_pos : 0 < B.volume :=
  prod_pos fun i _ => Nat.cast_pos.mpr (B.width_pos i)

theorem mass_le (h : B.UpperRadii u v e c U) :
    ∑ α ∈ S, atomRadius u v α ≤ (1+2/c)^(r+2) * B.volume := by
  have hm := B.moment_le (S:=S) h (fun _ => 0)
  simpa [moment,momentCoefficient,occurrence,volume] using hm

theorem row_moment_le_volume (h : B.UpperRadii u v e c U) (i : Fin (r+2)) (k : ℕ) (hk : 0 < k) :
    ∑ α ∈ S, atomRadius u v α * B.scaledOccupation α i ^ k ≤
      momentCoefficient c U k * e i * ((1+2/c)^(r+2)*B.volume) := by
  classical
  have hm := B.moment_le (S:=S) h (Pi.single i k)
  unfold moment at hm
  have he : (∏ j, occurrence (e j) ((Pi.single i k : Fin (r+2) → ℕ) j)) = e i := by
    rw [prod_single_exponent (fun j n => occurrence (e j) n) (fun _ => by simp [occurrence])]
    simp [occurrence,hk.ne']
  rw [he] at hm
  simpa only [prod_single_exponent (hf:=fun _ => pow_zero _),
    prod_single_exponent (hf:=fun _ => (show momentCoefficient c U 0 = 1 by simp [momentCoefficient])),
    volume] using hm

def spectralUpper (c U δ : ℝ) : ℝ :=
  (δ^2)⁻¹*(r+3:ℝ)*((1+2/c)^(r+2)*max 1 (momentCoefficient c U 2))

theorem count_spatial_hessian_upper (h : B.UpperRadii u v e c U)
    (hδ : 0 < δ) (hpole : ∀ α ∈ S, atomRadius u v α ≤ 1-δ) (hφ : φ 0 = 0) :
    pressureQuadratic S u v ψ φ ≤ spectralUpper (r:=r) c U δ * B.volume * B.diagonal e ψ φ := by
  let P := (δ^2)⁻¹*(r+3:ℝ)
  let G := (1+2/c)^(r+2)
  let L := G*max 1 (momentCoefficient c U 2)*B.volume
  let p : Atom r d → ℝ := atomRadius u v
  have hP : 0 ≤ P := by unfold P; positivity
  have hG : 0 ≤ G := by have := h.decay; unfold G; positivity
  have hL : 0 ≤ L := by
    unfold L
    exact mul_nonneg (mul_nonneg hG (zero_le_one.trans (le_max_left _ _))) B.volume_pos.le
  have hmass : ∑ α ∈ S, p α ≤ L := (B.mass_le (S:=S) h).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hG (le_max_left _ _)) B.volume_pos.le)
  have hrow (i : Fin (r+2)) : ∑ α ∈ S, p α*(B.scaledOccupation α i)^2 ≤ L*e i := by
    refine (B.row_moment_le_volume (S:=S) h i 2 (by norm_num)).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 (momentCoefficient c U 2)) (h.odds i))
      (mul_nonneg hG B.volume_pos.le)).trans_eq (by unfold L; ring)
  have hterm (α : Atom r d) (hα : α ∈ S) :
      binaryCurvature (affineColorLog α u v)*(affineColorLog α ψ φ)^2 ≤
        P*(p α*ψ^2+∑ i, p α*(B.scaledOccupation α i)^2 * ((B.width i:ℝ)*φ i.succ)^2) := by
    have hcv := curvature_of_pole α hδ (hpole α hα)
    have hsq := LargeBox.Saddle.affine_sq (α:=α) ψ φ hφ
    have hbound (i : Fin (r+2)) :
        ((α.val i.succ:ℝ)*φ i.succ)^2 =
          (B.scaledOccupation α i)^2*((B.width i:ℝ)*φ i.succ)^2 := by
      rw [← mul_pow]
      unfold scaledOccupation
      have hw := (Nat.cast_pos.mpr (B.width_pos i) : (0:ℝ) < B.width i).ne'
      rw [← mul_assoc,div_mul_cancel₀ _ hw]
    simp_rw [hbound] at hsq
    refine (mul_le_mul hcv hsq (sq_nonneg _) (div_nonneg (exp_pos _).le (sq_nonneg _))).trans_eq ?_
    calc
      _ = P*(p α*(ψ^2+∑ i, (B.scaledOccupation α i)^2*((B.width i:ℝ)*φ i.succ)^2)) := by
        unfold P p
        ring
      _ = _ := by
        congr 1
        rw [mul_add,mul_sum]
        congr 1
        exact sum_congr rfl (fun _ _ => by ring)
  have hs := sum_le_sum (s:=S) hterm
  unfold pressureQuadratic
  refine hs.trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_comm (s:=S),spectralUpper,diagonal]
  have ht : (∑ α ∈ S, p α)*ψ^2 +
      ∑ i, ∑ α ∈ S, p α*(B.scaledOccupation α i)^2*((B.width i:ℝ)*φ i.succ)^2 ≤
      L*ψ^2 + ∑ i, L*e i*((B.width i:ℝ)*φ i.succ)^2 := by
    refine add_le_add (mul_le_mul_of_nonneg_right hmass (sq_nonneg _)) ?_
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left ht hP).trans_eq ?_
  have hE : L*ψ^2 + ∑ i, L*e i*((B.width i:ℝ)*φ i.succ)^2 = L*B.diagonal e ψ φ := by
    rw [diagonal,mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [hE]
  unfold P L G diagonal
  ring

def spatialPhase (e : Fin (r+2) → ℝ) (R : ℝ) (w : Phases r) : Fin (r+3) → ℝ :=
  Fin.cons 0 (fun i : Fin (r+2) => w i.succ/((B.width i:ℝ)*√(R*e i)))

def normalizedQuadratic (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ)
    (e : Fin (r+2) → ℝ) (R : ℝ) (w : Phases r) : ℝ :=
  pressureQuadratic S u v (w 0/√R) (B.spatialPhase e R w)

theorem normalized_diagonal (hR : 0 < R) (he : ∀ i, 0 < e i) (w : Phases r) :
    R*B.diagonal e (w 0/√R) (B.spatialPhase e R w) = ∑ i, (w i)^2 := by
  rw [diagonal,mul_add,mul_sum,Fin.sum_univ_succ (fun i => (w i)^2)]
  congr 1
  · rw [div_pow,sq_sqrt hR.le,mul_div_cancel₀ _ hR.ne']
  · apply sum_congr rfl
    intro i _
    have hw : (0:ℝ) < B.width i := Nat.cast_pos.mpr (B.width_pos i)
    have hs := mul_pos hR (he i)
    rw [spatialPhase,Fin.cons_succ,show (B.width i:ℝ)*(w i.succ/(B.width i*√(R*e i))) =
      w i.succ/√(R*e i) by field_simp]
    rw [div_pow,sq_sqrt hs.le,← mul_assoc R (e i),mul_div_cancel₀ _ hs.ne']

theorem normalized_hessian_bounds (hS : B.Coverage S) (h₁ : B.Radii u v e T C κ)
    (h₂ : B.UpperRadii u v e c U) (hR : 0 < R) (hK : 0 < K) (hKv : R ≤ K*B.volume)
    {K' : ℝ} (hKu : B.volume ≤ K'*R)
    (hδ : 0 < δ) (hpole : ∀ α ∈ S, atomRadius u v α ≤ 1-δ) (w : Phases r) :
    (B.floorMass T C κ/(K*phaseBound r)) * ∑ i, (w i)^2 ≤
      B.normalizedQuadratic S u v e R w ∧
    B.normalizedQuadratic S u v e R w ≤ spectralUpper (r:=r) c U δ*K' * ∑ i, (w i)^2 := by
  have hp : ∀ α ∈ S, atomRadius u v α < 1 := fun α hα =>
    (hpole α hα).trans_lt (by linarith only [hδ])
  have hφ : B.spatialPhase e R w 0 = 0 := rfl
  have hlo := B.count_spatial_hessian_lower hS h₁ hK hKv hp hφ (ψ:=w 0/√R)
  rw [B.normalized_diagonal hR h₁.odds_pos] at hlo
  refine ⟨?_,?_⟩
  · rw [normalizedQuadratic,div_mul_eq_mul_div,div_le_iff₀ (mul_pos hK phaseBound_pos)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hK] at hlo
    linarith only [hlo]
  · have hS₀ : 0 ≤ spectralUpper (r:=r) c U δ := by
      have := h₂.decay
      unfold spectralUpper
      positivity
    have hd : 0 ≤ B.diagonal e (w 0/√R) (B.spatialPhase e R w) :=
      add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (h₁.odds_pos i).le (sq_nonneg _))
    unfold normalizedQuadratic
    refine (B.count_spatial_hessian_upper h₂ hδ hpole hφ).trans ?_
    rw [← B.normalized_diagonal hR h₁.odds_pos w]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKu hS₀) hd).trans_eq ?_
    ring

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
