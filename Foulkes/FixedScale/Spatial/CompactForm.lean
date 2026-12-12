import Foulkes.FixedScale.Spatial.Quadratic
import Foulkes.FixedScale.LargeBox.Subsequence

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology Transition
open LargeBox (Phases)
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u) (joint : Bool)

def halfForm (v : Phases r) := z.quadratic z.v (countPhase joint (z.scale joint v))
  (angle (z.scale joint v))/2

def phaseLinear (α : Atom (r+2) d) : Phases r →ₗ[ℝ] ℝ where
  toFun v := logAt α (countPhase joint (z.scale joint v)) (angle (z.scale joint v))
  map_add' v w := by
    cases joint <;> simp [countPhase,angle,logAt,mul_add,sum_add_distrib]; ring
  map_smul' c v := by
    cases joint <;> simp [countPhase,angle,logAt,mul_add,mul_sum,mul_left_comm c]

def form : LinearMap.BilinForm ℝ (Phases r) :=
  ∑ α ∈ parts (r+2) d 2, (binaryCurvature (logAt α u z.v)/2) •
    LinearMap.mk₂ ℝ (fun v w => z.phaseLinear joint α v * z.phaseLinear joint α w)
      (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
      (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])

theorem form_diag (v : Phases r) :
    z.form joint v v = z.halfForm joint v := by
  simp only [form,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.mk₂_apply,smul_eq_mul,
    halfForm,quadratic,Box.pressureQuadratic,pad_logAt,sum_div]
  apply sum_congr rfl
  intro α _
  change _ * (z.phaseLinear joint α v * z.phaseLinear joint α v) = _ * (z.phaseLinear joint α v)^2/2
  ring

theorem form_nonneg (v : Phases r) : 0 ≤ z.form joint v v := by
  rw [form_diag,halfForm,quadratic,Box.pressureQuadratic]
  exact div_nonneg (sum_nonneg fun α _ => mul_nonneg (Box.binaryCurvature_nonneg _) (sq_nonneg _))
    (by norm_num)

theorem form_symm (v y : Phases r) : z.form joint v y = z.form joint y v := by
  simp only [form,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.mk₂_apply,smul_eq_mul]
  exact sum_congr rfl fun α _ => by rw [mul_comm (z.phaseLinear joint α v)]

theorem form_unit (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (i : Fin (r+3)) :
    z.form joint (Pi.single i 1) (Pi.single i 1) ≤ spectralCost r M/2 := by
  let v : Phases r := Pi.single i 1
  have ht : ∑ j, v j^2 = 1 := by
    rw [sum_eq_single i]; simp [v]
    · intro j _ hji; simp [v,hji]
    · simp
  have hu := z.quadratic_upper hw hm (v:=z.v) (fun j =>
    le_add_of_nonneg_right (half_pos (slack_pos z.neg j)).le)
    (countPhase joint (z.scale joint v)) (angle (z.scale joint v))
  rw [form_diag,halfForm]
  exact div_le_div_of_nonneg_right (hu.trans (mul_le_of_le_one_right (upper_pos _ _).le
    ((z.diagonal_scale joint v).trans_eq ht))) (by norm_num)

def matrix (i j : Fin (r+3)) := LinearMap.BilinForm.toMatrix' (z.form joint) i j

theorem matrix_entry (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (i j : Fin (r+3)) :
    |z.matrix joint i j| ≤ spectralCost r M/2 := by
  let v : Phases r := Pi.single i 1
  let y : Phases r := Pi.single j 1
  have hp := z.form_nonneg joint (v+y)
  have hn := z.form_nonneg joint (v-y)
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,z.form_symm joint y v] at hp hn
  rw [matrix,LinearMap.BilinForm.toMatrix'_apply]
  change |z.form joint v y| ≤ _
  have hi : z.form joint v v ≤ _ := z.form_unit joint hw hm i
  have hj : z.form joint y y ≤ _ := z.form_unit joint hw hm j
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {D : ℕ → ℕ} {W : ℕ → Fin (r+2) → ℝ} {U : ℕ → ℝ}

theorem form_subsequence (Z : ∀ t, Saddle (D t) (W t) (U t))
    (h : ∀ᶠ t in atTop, 2^(r+3) < W t 0 ∧ -M ≤ U t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : Phases r → ℝ, ∀ v,
      Tendsto (fun t => (Z (φ t)).halfForm joint v) atTop (𝓝 (q v)) := by
  let m := spectralCost r M/2
  let a : Fin (r+3) → Fin (r+3) → ℝ := fun _ _ => -m
  let b : Fin (r+3) → Fin (r+3) → ℝ := fun _ _ => m
  have hp : ∀ᶠ t in atTop, (Z t).matrix joint ∈ Set.Icc a b :=
    h.mono fun t ht => ⟨fun i j => (abs_le.mp ((Z t).matrix_entry joint ht.1 ht.2 i j)).1,
      fun i j => (abs_le.mp ((Z t).matrix_entry joint ht.1 ht.2 i j)).2⟩
  obtain ⟨L,_,φ,hφ,hL⟩ := isCompact_Icc.tendsto_subseq' hp.frequently
  refine ⟨φ,hφ,fun v => ∑ i, ∑ j, v i * L i j * v j, fun v => ?_⟩
  have he (t) : (Z t).halfForm joint v =
      ∑ i, ∑ j, v i * (Z t).matrix joint i j * v j := by
    rw [← form_diag,← Matrix.toBilin'_toMatrix' ((Z t).form joint),
      Matrix.toBilin'_apply]; rfl
  simp_rw [he]
  exact tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL i) j).const_mul (v i)).mul_const (v j)

end
end Foulkes.FixedScale.Spatial.Saddle
