import Foulkes.FixedScale.Diagonal.Kernel

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r} {A C T Θ δ : ℝ}

def boseMoment (z : Saddle x n d) (b e : ℕ)
    (F : (Fin (r+1) → ℕ) → ℕ → ℝ) (ρ q : ℝ) :=
  tableSum (r+1) b e (fun f j => F f j * boseKernel (expAt z f j) ρ q)

theorem boseMoment_point (z : Saddle x n d) (h : Controls z A T Θ δ)
    {ρ q : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (f : Fin (r+1) → ℕ) (j : ℕ) :
    |boseKernel (expAt z f j) ρ q| ≤ ((poleGap A)^2)⁻¹ * exp (-(δ*Color.size f)) := by
  have hp : expAt z f j ∈ Set.Icc (0:ℝ) (exp (-A⁻¹)) :=
    ⟨(exp_pos _).le,expAt_pole z h f j⟩
  rw [abs_of_nonneg (boseKernel_nonneg h.regular.one hp hρ hq)]
  exact (boseKernel_upper h.regular.one hp hρ hq).trans
    ((mul_le_mul_of_nonneg_right (expAt_geom z h f j) (inv_nonneg.mpr (sq_nonneg _))).trans_eq
      (mul_comm _ _))

theorem boseMoment_diff_bound (hs : Controls (src x) A T Θ δ)
    (ht : Controls (tgt x) A T Θ δ) (hδ : 0 < δ) (hC : 0 ≤ C) (hb : (x.b:ℝ) ≤ C*x.a)
    {ρ q R Q : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hR : R ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1)
    {k p : ℕ} {K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (F G : (Fin (r+1) → ℕ) → ℕ → ℝ)
    (hF : ∀ f j, j ≤ x.b-k → |F f j| ≤ K*(1+Color.size f)^p)
    (hG : ∀ f j, j ≤ x.a-k → |G f j| ≤ K*(1+Color.size f)^p)
    (hFG : ∀ f j, j ≤ x.a-k → |F f j-G f j| ≤ η*(1+Color.size f)^p) :
    |(boseMoment (src x) x.b (x.b-k) F ρ q-boseMoment (tgt x) x.b (x.a-k) G R Q)/x.a| ≤
      momentConstant (r+1) δ (p+1) *
        (K*((poleGap A)^2)⁻¹*(((x.b:ℝ)-x.a)/x.a) +
          2*(η*((poleGap A)^2)⁻¹+K*kernelLipschitz A*kernelError x C ρ q R Q)) := by
  let g := ((poleGap A)^2)⁻¹
  let L := kernelLipschitz A
  let e := kernelError x C ρ q R Q
  have hg : 0 ≤ g := inv_nonneg.mpr (sq_nonneg _)
  have hL : 0 ≤ L := by change 0 ≤ g+2*g^2; positivity
  have he : 0 ≤ e := add_nonneg (add_nonneg (displacement_nonneg hC) (abs_nonneg _)) (abs_nonneg _)
  have hk : 0 ≤ K*g := mul_nonneg hK hg
  have hE : 0 ≤ η*g+K*L*e := by positivity
  unfold boseMoment
  refine table_match_bound (by have := x.a_ge_two; omega) (Nat.sub_le_sub_right x.a_le_b _)
    (Nat.sub_le _ _) (by have := x.a_le_b; omega) x.a_le_b hδ hk hE _ _ ?_ ?_
  · intro f j hj
    rw [abs_mul]
    have hh := mul_le_mul (hF f j hj) (boseMoment_point _ hs hρ hq f j) (abs_nonneg _) (by positivity)
    have hm : 1 ≤ (1+(Color.size f:ℝ)) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [pow_succ]
    refine hh.trans ?_
    calc
      _ = K*g*(1+Color.size f)^p * exp (-(δ*Color.size f)) := by unfold g; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (show 0 ≤ (1+(Color.size f:ℝ))^p by positivity) hm) hk) (exp_pos _).le
  · intro f j hj
    let p₁ := boseKernel (expAt (src x) f j) ρ q
    let p₂ := boseKernel (expAt (tgt x) f j) R Q
    let m := 1+(Color.size f:ℝ)
    let z := exp (-(δ*Color.size f))
    have hm : 1 ≤ m := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hps : |p₁| ≤ g*z := boseMoment_point _ hs hρ hq f j
    have hpq : |p₁-p₂| ≤ L*e*m*z := kernel_point_bound hC hb hs ht hδ hρ hq hR hQ f
      (hj.trans ((Nat.sub_le _ _).trans x.a_le_b))
    have h₁ : |(F f j-G f j)*p₁| ≤ η*m^p*(g*z) := by
      rw [abs_mul]
      exact mul_le_mul (hFG f j hj) hps (abs_nonneg _) (by positivity)
    have h₂ : |G f j*(p₁-p₂)| ≤ K*m^p*(L*e*m*z) := by
      rw [abs_mul]
      exact mul_le_mul (hG f j hj) hpq (abs_nonneg _) (by positivity)
    change |F f j*p₁-G f j*p₂| ≤ (η*g+K*L*e)*m^(p+1)*z
    rw [show F f j*p₁-G f j*p₂ = (F f j-G f j)*p₁ + G f j*(p₁-p₂) by ring, pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hh := mul_nonneg (mul_nonneg (mul_nonneg hη hg) (pow_nonneg (zero_le_one.trans hm) p))
      (mul_nonneg (sub_nonneg.mpr hm) (exp_pos (-(δ*(Color.size f:ℝ)))).le)
    linarith only [hh]

end
end Foulkes.FixedScale.Diagonal
