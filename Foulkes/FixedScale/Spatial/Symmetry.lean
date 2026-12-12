import Foulkes.FixedScale.Spatial.Objective

namespace Foulkes.FixedScale.Spatial
open Finset Real Equiv
noncomputable section
variable {k d l : ℕ} {v w : Fin k → ℝ} {u b : ℝ}

def extend (σ : Perm (Fin k)) : Perm (Fin (k+1)) where
  toFun := Fin.cons 0 (fun i => (σ i).succ)
  invFun := Fin.cons 0 (fun i => (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

def relabel (d : ℕ) (σ : Perm (Fin k)) := LargeBox.permute d (extend σ)

theorem part_relabel (σ : Perm (Fin k)) (α : Atom k d) :
    part (relabel d σ α) = part α ∘ σ := by
  funext i; simp [part,relabel,LargeBox.permute,extend]

theorem log_relabel (σ : Perm (Fin k)) (α : Atom k d) :
    logAt (relabel d σ α) u (v ∘ σ) = logAt α u v := by
  rw [logAt,part_relabel,logAt]
  exact congrArg (u + ·) (Equiv.sum_comp σ (fun i => (part α i:ℝ)*v i))

theorem pressure_relabel (σ : Perm (Fin k)) :
    pressure (parts k d l) u (v ∘ σ) = pressure (parts k d l) u v := by
  simp only [pressure,parts,sum_filter]
  symm
  apply Fintype.sum_equiv (relabel d σ)
  intro α
  rw [log_relabel,part_relabel]
  simp only [Function.comp_apply,Equiv.sum_comp]

theorem load_relabel (σ : Perm (Fin k)) (i : Fin k) :
    load (parts k d l) u (v ∘ σ) i = load (parts k d l) u v (σ i) := by
  simp only [load,parts,sum_filter]
  symm
  apply Fintype.sum_equiv (relabel d σ)
  intro α
  rw [log_relabel,part_relabel]
  simp only [Function.comp_apply,Equiv.sum_comp]

theorem sorted_of_min (hw : StrictAnti w) (hv : v ∈ Domain k b)
    (hm : IsMinOn (objective (parts k d l) u w) (Domain k b) v) : Antitone v := by
  intro i j hij
  by_contra! h
  have hne : i ≠ j := ne_of_apply_ne v h.ne
  let σ := Equiv.swap i j
  have hsum : (∑ a, w a * (-(v ∘ σ) a)) =
      ∑ a, w a * (-v a) - (w i - w j)*(v j-v i) := by
    have h₁ (a : Fin k) : w a * (-(v ∘ σ) a) =
        w a * (-v a) - (if a=i then w i * (v j-v i) else 0) +
          (if a=j then w j * (v j-v i) else 0) := by
      by_cases ha : a=i
      · subst a; simp [σ,hne];ring
      by_cases hb : a=j
      · subst a; simp [σ,Ne.symm hne];ring
      simp [σ,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
    simp_rw [h₁,sum_add_distrib,sum_sub_distrib]
    simp;ring
  have hl : objective (parts k d l) u w v ≤ objective (parts k d l) u w (v ∘ σ) := hm (fun i => hv (σ i))
  rw [objective,objective,pressure_relabel,hsum] at hl
  linarith only [hl,mul_pos (sub_pos.mpr (hw (lt_of_le_of_ne hij hne))) (sub_pos.mpr h)]

theorem strict_of_load (hw : StrictAnti w) (hv : Antitone v)
    (hs : ∀ i, load (parts k d l) u v i = w i) : StrictAnti v := by
  intro i j hij
  apply lt_of_le_of_ne (hv hij.le)
  intro he
  have heq : v ∘ swap i j = v := by
    funext t
    by_cases h : t = i
    · simp [h,he]
    by_cases h' : t = j
    · simp [h',he]
    simp [swap_apply_of_ne_of_ne h h']
  have hl := load_relabel (v:=v) (d:=d) (l:=l) (u:=u) (swap i j) i
  rw [heq,swap_apply_left,hs,hs] at hl
  exact (hw hij).ne' hl

end
end Foulkes.FixedScale.Spatial
