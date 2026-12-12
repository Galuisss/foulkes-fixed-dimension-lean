import Foulkes.FixedScale.LargeBox.KernelLimit

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real MeasureTheory Filter Topology
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}

def localPhase (α : Atom r d) : Phases r →ₗ[ℝ] ℝ where
  toFun v := affineColorLog α (z.scale v 0) (spatialPhase (z.scale v))
  map_add' := by
    intro v w
    simp only [affineColorLog,Fin.sum_univ_succ (n:=r+2),spatialPhase,Fin.cons_zero,Fin.cons_succ,
      mul_zero,zero_add,map_add,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' := by
    intro c v
    simp only [affineColorLog,Fin.sum_univ_succ (n:=r+2),spatialPhase,Fin.cons_zero,Fin.cons_succ,
      mul_zero,zero_add,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sum,
      mul_left_comm c]

def bilinear : LinearMap.BilinForm ℝ (Phases r) :=
  ∑ α : Atom r d, (binaryCurvature (affineColorLog α z.u z.v)/2) •
    LinearMap.mk₂ ℝ (fun v w => z.localPhase α v * z.localPhase α w)
      (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
      (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])

theorem bilinear_eval (v w : Phases r) :
    z.bilinear v w =
      ∑ α : Atom r d, (binaryCurvature (affineColorLog α z.u z.v)/2) *
        (z.localPhase α v * z.localPhase α w) := by
  simp only [bilinear,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.mk₂_apply,smul_eq_mul]

theorem bilinear_diag (v : Phases r) : z.bilinear v v = z.halfForm v := by
  rw [z.bilinear_eval,halfForm,quadratic,sum_div]
  apply sum_congr rfl
  intro α _
  change _ * (z.localPhase α v * z.localPhase α v) = _ * (z.localPhase α v)^2/2
  ring

theorem bilinear_symm (v w : Phases r) : z.bilinear v w = z.bilinear w v := by
  rw [z.bilinear_eval,z.bilinear_eval]
  exact sum_congr rfl fun α _ => by rw [mul_comm (z.localPhase α v)]

theorem bilinear_nonneg (v : Phases r) : 0 ≤ z.bilinear v v := by
  rw [z.bilinear_diag,halfForm,quadratic]
  exact div_nonneg (sum_nonneg fun α _ => mul_nonneg
    ((exp_pos _).le.trans (z.curvature_lower α)) (sq_nonneg _)) (by norm_num)

theorem half_lower (h : z.Regular A) (v : Phases r) :
    ‖v‖^2 ≤ (18*A*phaseBound r)*z.halfForm v := by
  have h₁ := z.quadratic_lower (z.scale v 0) (spatialPhase (z.scale v)) h rfl
  rw [z.scaled_diagonal] at h₁
  unfold halfForm
  linarith only [h₁,norm_sq_le v]

def matrixBound (r : ℕ) (A : ℝ) := curvatureBound A*((r:ℝ)+3)*upperBound r A / 2

theorem bilinear_unit (h : z.Regular A) (i : Fin (r+3)) :
    z.bilinear (Pi.single i 1) (Pi.single i 1) ≤ matrixBound r A := by
  let v : Phases r := Pi.single i 1
  have h₁ := z.quadratic_upper (z.scale v 0) (spatialPhase (z.scale v)) h rfl
  rw [mul_assoc _ (n:ℝ),z.scaled_diagonal,show ∑ j, v j^2 = 1 by
    rw [sum_eq_single i]; simp [v]
    · intro j _ hji; simp [v,hji]
    · simp,mul_one] at h₁
  rw [z.bilinear_diag]
  exact div_le_div_of_nonneg_right h₁ (by norm_num)

def matrix (i j : Fin (r+3)) := LinearMap.BilinForm.toMatrix' z.bilinear i j

theorem matrix_entry (h : z.Regular A) (i j : Fin (r+3)) :
    |z.matrix i j| ≤ matrixBound r A := by
  let v : Phases r := Pi.single i 1
  let w : Phases r := Pi.single j 1
  have hp := z.bilinear_nonneg (v+w)
  have hm := z.bilinear_nonneg (v-w)
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,z.bilinear_symm w v] at hp hm
  have h₁ : z.bilinear v v ≤ matrixBound r A := z.bilinear_unit h i
  have h₂ : z.bilinear w w ≤ matrixBound r A := z.bilinear_unit h j
  rw [matrix,LinearMap.BilinForm.toMatrix'_apply]
  change |z.bilinear v w| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Foulkes.FixedScale.LargeBox.Saddle
