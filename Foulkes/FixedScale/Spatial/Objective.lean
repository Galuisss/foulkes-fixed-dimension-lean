import Foulkes.FixedScale.Spatial.Lower

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {k d : ℕ} {u b : ℝ} {v w : Fin k → ℝ}

def pressure (S : Finset (Atom k d)) (u : ℝ) (v : Fin k → ℝ) :=
  ∑ α ∈ S, binaryPotential (logAt α u v)

def objective (S : Finset (Atom k d)) (u : ℝ) (w v : Fin k → ℝ) :=
  pressure S u v + ∑ i, w i * (-v i)

def Domain (k : ℕ) (b : ℝ) : Set (Fin k → ℝ) := {v | ∀ i, v i ≤ b}

def NonemptyParts (S : Finset (Atom k d)) := ∀ α ∈ S, 1 ≤ ∑ i, part α i

theorem nonsingleton (k d : ℕ) : NonemptyParts (parts k d 2) :=
  fun _ h => (by decide : 1 ≤ 2).trans (mem_filter.mp h).2

theorem objective_continuous {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (w : Fin k → ℝ) (hu : u ≤ 0) (hb : b < 0) :
    ContinuousOn (objective S u w) (Domain k b) := by
  apply continuousOn_of_forall_continuousAt
  intro v hv
  have hl (α) (hα : α ∈ S) : ContinuousAt (fun y => binaryPotential (logAt α u y)) v :=
    (hasDerivAt_binaryPotential (logAt_neg hu (fun i => (hv i).trans_lt hb) (hs α hα))).continuousAt.comp
      (f:=logAt α u) ((continuous_const.add (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))).continuousAt)
  unfold objective pressure
  exact (tendsto_finsetSum S fun α hα => (hl α hα).tendsto).add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i).neg).continuousAt

theorem objective_min {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (hw : ∀ i, 0 < w i) (hu : u ≤ 0) (hb : b < 0) :
    ∃ v ∈ Domain k b, IsMinOn (objective S u w) (Domain k b) v := by
  let p : Fin k → ℝ := fun _ => b
  let M := objective S u w p
  let K := Set.Icc (fun i => -M/w i) p
  have hh {v : Fin k → ℝ} (hv : v ∈ Domain k b) (hM : objective S u w v ≤ M) : v ∈ K := by
    have hneg (i) := (hv i).trans_lt hb
    have hp : 0 ≤ pressure S u v :=
      sum_nonneg fun α hα => binaryPotential_nonneg (logAt_neg hu hneg (hs α hα))
    refine ⟨fun i => ?_,hv⟩
    have he := (single_le_sum (f:=fun j => w j*(-v j)) (fun j _ =>
      mul_nonneg (hw j).le (neg_nonneg.mpr (hneg j).le)) (mem_univ i)).trans
        ((le_add_of_nonneg_left hp).trans hM)
    exact (div_le_iff₀ (hw i)).mpr (by linarith only [he])
  have hk := hh (v:=p) (fun _ => le_rfl) le_rfl
  obtain ⟨v,hv,he⟩ := (show IsCompact K from isCompact_Icc).exists_isMinOn
    ⟨p,hk⟩ ((objective_continuous hs w hu hb).mono fun _ h => h.2)
  refine ⟨v,hv.2,fun y hy => ?_⟩
  rcases le_total (objective S u w y) M with ht|ht
  · exact he (hh hy ht)
  · exact (he hk).trans ht

def perturb (v : Fin k → ℝ) (i : Fin k) (t : ℝ) (j : Fin k) := v j + if j=i then t else 0

theorem perturb_zero (v : Fin k → ℝ) (i) : perturb v i 0 = v := by
  funext j; simp [perturb]

theorem objective_deriv {S : Finset (Atom k d)} (hs : NonemptyParts S) (w : Fin k → ℝ)
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) (i) :
    HasDerivAt (fun t => objective S u w (perturb v i t)) (load S u v i - w i) 0 := by
  have he (α : Atom k d) (t : ℝ) : logAt α u (perturb v i t) = logAt α u v + part α i*t := by
    simp only [logAt,perturb,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    ring
  have hp (α) (hα : α ∈ S) : HasDerivAt (fun t => binaryPotential (logAt α u (perturb v i t)))
      ((part α i:ℝ)*binaryDensity (logAt α u v)) 0 := by
    simp_rw [he]
    have h₁ := ((hasDerivAt_id (0:ℝ)).const_mul (part α i:ℝ)).const_add (logAt α u v)
    have h₂ : HasDerivAt binaryPotential (binaryDensity (logAt α u v))
        ((fun t : ℝ => logAt α u v + part α i*t) 0) := by
      simp only [mul_zero,add_zero]
      exact hasDerivAt_binaryPotential (logAt_neg hu hv (hs α hα))
    simpa only [Function.comp_def,id_eq,mul_one,one_mul,mul_comm] using h₂.comp 0 h₁
  have hw (t : ℝ) : (∑ j,w j*(-perturb v i t j)) = (∑ j, w j*(-v j)) - w i*t := by
    simp [perturb,mul_add,mul_ite,mul_neg,sum_add_distrib,sum_neg_distrib,sub_eq_add_neg,add_comm]
  have hl : HasDerivAt (fun t => ∑ j,w j*(-perturb v i t j)) (-w i) 0 := by
    simp_rw [hw]
    simpa only [id_eq,mul_one,zero_sub] using! (hasDerivAt_const (0:ℝ) (∑ j,w j*(-v j))).sub
      ((hasDerivAt_id (0:ℝ)).const_mul (w i))
  exact (HasDerivAt.fun_sum hp).add hl

theorem load_optimal {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (hu : u ≤ 0) (hb : b < 0) (hv : v ∈ Domain k b)
    (hm : IsMinOn (objective S u w) (Domain k b) v) (i : Fin k) :
    load S u v i ≤ w i ∧ (v i < b → load S u v i = w i) := by
  let f (t : ℝ) := objective S u w (perturb v i t)
  have hd : HasDerivAt f (load S u v i-w i) 0 :=
    objective_deriv hs w hu (fun j => (hv j).trans_lt hb) i
  have hle (t : ℝ) (ht : t ≤ b-v i) : f 0 ≤ f t := by
    unfold f
    rw [perturb_zero]
    apply hm
    intro j
    by_cases hj : j=i
    · subst j; simp [perturb];linarith
    simpa [perturb,hj] using hv j
  constructor
  · apply sub_nonpos.mp
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < 0 at ht
    rw [slope_def_field,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hle _ (ht.le.trans (sub_nonneg.mpr (hv i))))) ht.le
  · intro hi
    have hloc : IsLocalMin f 0 :=
      (ge_mem_nhds (sub_pos.mpr hi)).mono hle
    exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero hd)

end
end Foulkes.FixedScale.Spatial
