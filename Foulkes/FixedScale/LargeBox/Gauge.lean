import Foulkes.FixedScale.RealSaddle
import Foulkes.FixedScale.FarSource
import Foulkes.FixedScale.SaddleTransfer

namespace Foulkes.FixedScale.LargeBox
open Finset Foulkes.Finite Real
noncomputable section
variable {k r d n : ℕ}

theorem sum_weight_eq {y : Fin k → ℝ} (f : ℝ → ℝ) :
    ∑ m : Sym (Fin k) d, f (multisetWeight y m) =
    ∑ α : InnerWeights k d, f (innerRealWeight y α) := by
  have he : ∑ α : InnerWeights k d, f (innerRealWeight y α) =
      ∑ α ∈ piAntidiag (univ : Finset (Fin k)) d, f (∏ i, y i ^ α i) :=
    sum_coe_sort _ (fun α : Fin k → ℕ => f (∏ i, y i ^ α i))
  rw [he,← map_sym_eq_piAntidiag,sym_univ,sum_map]
  apply sum_congr rfl
  intro m _
  apply congrArg f
  rw [multisetWeight,prod_multiset_map_count]
  exact prod_subset (subset_univ _) fun i _ h => by
    change y i ^ (m : Multiset (Fin k)).count i = 1
    simp [Multiset.count_eq_zero.mpr (show i ∉ (m : Multiset (Fin k)) by simpa using h)]

theorem exp_weight (α : InnerWeights (k+1) d) (u : ℝ) (v : Fin (k+1) → ℝ) :
    exp (affineColorLog α u v) = exp u * innerRealWeight (fun i => exp (v i)) α := by
  simp only [affineColorLog,exp_add,exp_sum,exp_nat_mul,innerRealWeight]

def point (u : ℝ) (v : Fin (r+3) → ℝ) : DiscretePoint r :=
  ⟨fun i => exp (v i),exp u⟩

theorem objective_eq (hd : 0 < d) (w : Fin (r+3) → ℝ)
    (hw : ∑ i, w i = (d:ℝ)*n) (u : ℝ) (v : Fin (r+3) → ℝ) :
    (point u v).objective n d w =
      pureEulerObjective d (fun i => w i / d) (fun i => u + (d:ℝ) * v i) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : discretePressure (fun i => exp (v i)) d (exp u) =
      pureEulerPressure (r+3) d (fun i => u + (d:ℝ)*v i) := by
    rw [discretePressure,sum_weight_eq (f:=fun z => -log (1 - exp u * z))]
    apply sum_congr rfl
    intro α _
    rw [binaryPotential,(colorLogParameter_affine α u v).resolve_right hd.ne',← exp_weight]; rfl
  have hsum : (∑ i, (w i/d) * -(u+(d:ℝ)*v i)) = -((n:ℝ)*u) - ∑ i, w i*v i := by
    have he' (i : Fin (r+3)) : (w i/d) * -(u+(d:ℝ)*v i) =
        w i*(-u/d) - w i*v i := by field_simp; ring
    simp_rw [he',sum_sub_distrib,← sum_mul,hw]
    field_simp
  simp only [DiscretePoint.objective,point,log_exp,pureEulerObjective,he,hsum]
  ring

def permute (d : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (InnerWeights k d) where
  toFun α := ⟨α.val ∘ σ,mem_piAntidiag.mpr
    ⟨(Equiv.sum_comp σ _).trans (mem_piAntidiag.mp α.property).1,by simp⟩⟩
  invFun α := ⟨α.val ∘ σ.symm,mem_piAntidiag.mpr
    ⟨(Equiv.sum_comp σ.symm _).trans (mem_piAntidiag.mp α.property).1,by simp⟩⟩
  left_inv α := Subtype.ext (funext fun i => congrArg α.val (σ.apply_symm_apply i))
  right_inv α := Subtype.ext (funext fun i => congrArg α.val (σ.symm_apply_apply i))

theorem pressure_permute (d : ℕ) (σ : Equiv.Perm (Fin k)) (z : Fin k → ℝ) :
    pureEulerPressure k d (z ∘ σ) = pureEulerPressure k d z := by
  symm
  apply Fintype.sum_equiv (permute d σ)
  intro α
  exact congrArg binaryPotential (congrArg (· / (d:ℝ))
    (Equiv.sum_comp σ (fun i => (α.val i:ℝ) * z i)).symm)

theorem saddle_sorted {w z : Fin k → ℝ} (hd : 0 < d) (hw : Antitone w)
    (hw' : ∀ i, 0 < w i) (hz : ∀ i, z i < 0)
    (hmin : ∀ p, (∀ i, p i < 0) → pureEulerObjective d w z ≤ pureEulerObjective d w p) :
    Antitone z := by
  intro i j hij
  by_contra! h
  have hne : i ≠ j := ne_of_apply_ne z h.ne
  let σ := Equiv.swap i j
  have hsum : (∑ a, w a * (-(z ∘ σ) a)) =
      ∑ a, w a * (-z a) - (w i - w j)*(z j-z i) := by
    have h₁ (a : Fin k) : w a * (-(z ∘ σ) a) =
        w a * (-z a) - (if a=i then w i * (z j-z i) else 0) +
          (if a=j then w j * (z j-z i) else 0) := by
      by_cases ha : a=i
      · subst a; simp [σ,hne]; ring
      by_cases hb : a=j
      · subst a; simp [σ,Ne.symm hne]; ring
      simp [σ,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
    simp_rw [h₁,sum_add_distrib,sum_sub_distrib]
    simp; ring
  have hle : pureEulerObjective d w (z ∘ σ) ≤ pureEulerObjective d w z := by
    rw [pureEulerObjective,pureEulerObjective,pressure_permute,hsum]
    exact add_le_add_right (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hw hij))
      (sub_nonneg.mpr h.le))) _
  have he := (existsUnique_pureEuler_min hd hw').unique ⟨hz,hmin⟩
    ⟨fun a => hz (σ a),fun p hp => hle.trans (hmin p hp)⟩
  exact h.ne (by simpa [σ] using congrFun he i)

theorem min_data {w : Fin (r+3) → ℝ} {u : ℝ} {v : Fin (r+3) → ℝ}
    (hd : 0 < d) (hw : Antitone w) (hw' : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = (d:ℝ)*n) (hs : EulerSaddleEquations d w u v) :
    u < 0 ∧ Antitone v ∧ ∀ t : ℝ, t < 0 → ∀ y : Fin (r+3) → ℝ, (∀ i, y i ≤ 0) →
      (point u v).objective n d w ≤ (point t y).objective n d w := by
  let z := fun i => u+(d:ℝ)*v i
  let l := fun i => w i/d
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hpar (α : InnerWeights (r+3) d) : colorLogParameter α z = affineColorLog α u v :=
    (colorLogParameter_affine α u v).resolve_right hd.ne'
  have hz (i) : z i < 0 := by
    rw [← colorLogParameter_pure hd z i,hpar]
    exact hs.2.1 _
  have hload (i) : pureEulerLoad d z i = l i := by
    simp_rw [pureEulerLoad,l,hpar,div_mul_eq_mul_div,← sum_div,hs.2.2 i]
  have hmin (p) (hp : ∀ i, p i < 0) : pureEulerObjective d l z ≤ pureEulerObjective d l p :=
    pureEuler_min_of_load_eq hd hz hp hload
  have ha := saddle_sorted hd (show Antitone l from fun i j h =>
    div_le_div_of_nonneg_right (hw h) hdp.le) (fun i => div_pos (hw' i) hdp) hz hmin
  refine ⟨by simpa [z,hs.1] using hz 0,?_,?_⟩
  · intro i j h
    exact le_of_mul_le_mul_left (le_of_add_le_add_left (ha h)) hdp
  · intro t ht y hy
    rw [objective_eq hd _ hsum,objective_eq hd _ hsum]
    exact hmin _ (fun i => add_neg_of_neg_of_nonpos ht (mul_nonpos_of_nonneg_of_nonpos hdp.le (hy i)))

end
end Foulkes.FixedScale.LargeBox
