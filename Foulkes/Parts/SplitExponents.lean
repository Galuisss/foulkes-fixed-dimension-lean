import Foulkes.Finite.Weights

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset Foulkes.Finite MvPolynomial

noncomputable section

variable {A : Type*}

def embedExponent (p : A → Prop) (b : Subtype p →₀ ℕ) : A →₀ ℕ :=
  b.embDomain ⟨Subtype.val,Subtype.val_injective⟩

@[simp]
theorem embedExponent_degree (p : A → Prop) (b : Subtype p →₀ ℕ) :
    (embedExponent p b).degree = b.degree := by
  change (b.embDomain (⟨Subtype.val,Subtype.val_injective⟩ : Subtype p ↪ A)).sum (fun _ k => k) =
    b.sum (fun _ k => k)
  rw [Finsupp.sum_embDomain]

@[simp]
theorem embedExponent_apply (p : A → Prop) (b : Subtype p →₀ ℕ) (x : A) (h : p x) :
    embedExponent p b x = b ⟨x,h⟩ :=
  Finsupp.embDomain_apply_self ⟨Subtype.val,Subtype.val_injective⟩ b ⟨x,h⟩

theorem embedExponent_apply_zero (p : A → Prop) (b : Subtype p →₀ ℕ) (x : A) (h : ¬p x) :
    embedExponent p b x = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨⟨y,hy⟩,rfl⟩; exact h hy)

theorem embedExponent_subtypeDomain (p : A → Prop) (b : A →₀ ℕ) (h : ∀ x, ¬p x → b x = 0) :
    embedExponent p (b.subtypeDomain p) = b := by
  ext x
  by_cases hx : p x
  · rw [embedExponent_apply _ _ _ hx,Finsupp.subtypeDomain_apply]
  · rw [embedExponent_apply_zero _ _ _ hx,h _ hx]

theorem embedExponent_partition (p : A → Prop) (b : A →₀ ℕ) :
    embedExponent p (b.subtypeDomain p) + embedExponent (fun x => ¬p x) (b.subtypeDomain (fun x => ¬p x)) = b := by
  ext x
  rw [Finsupp.add_apply]
  by_cases hx : p x
  · rw [embedExponent_apply _ _ _ hx,embedExponent_apply_zero (fun x => ¬p x) _ _ (not_not_intro hx),
      add_zero,Finsupp.subtypeDomain_apply]
  · rw [embedExponent_apply_zero _ _ _ hx,embedExponent_apply (fun x => ¬p x) _ _ hx,zero_add,Finsupp.subtypeDomain_apply]

private theorem partition_degree (p : A → Prop) (b : A →₀ ℕ) :
    (b.subtypeDomain p).degree + (b.subtypeDomain (fun x => ¬p x)).degree = b.degree := by
  rw [← embedExponent_degree p,← embedExponent_degree (fun x => ¬p x),← map_add,embedExponent_partition]

private theorem splitSigma_ext {p : A → Prop} {n : ℕ} {i j : Fin (n+1)}
    {u : DegreeExponent (Subtype p) i.val × DegreeExponent {x // ¬p x} (n-i.val)}
    {w : DegreeExponent (Subtype p) j.val × DegreeExponent {x // ¬p x} (n-j.val)}
    (hi : i = j) (hU : u.1.val = w.1.val) (hW : u.2.val = w.2.val) :
    (⟨i,u⟩ : Σ k : Fin (n+1), DegreeExponent (Subtype p) k.val × DegreeExponent {x // ¬p x} (n-k.val)) =
      ⟨j,w⟩ := by
  subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext hU) (Subtype.ext hW))

/-- Split an outer monomial by the number of its letters in an arbitrary part of the alphabet. -/
def splitDegreeExponent (p : A → Prop) (n : ℕ) :
    DegreeExponent A n ≃
      Σ k : Fin (n+1), DegreeExponent (Subtype p) k.val ×
        DegreeExponent {x // ¬p x} (n-k.val) where
  toFun b :=
    let u := b.val.subtypeDomain p
    let w := b.val.subtypeDomain (fun x => ¬p x)
    have hd : u.degree + w.degree = n := (partition_degree p b.val).trans b.property
    ⟨⟨u.degree,by omega⟩,⟨u,rfl⟩,⟨w,(Nat.eq_sub_of_add_eq (by omega : w.degree + u.degree = n))⟩⟩
  invFun b := ⟨embedExponent p b.2.1.val + embedExponent (fun x => ¬p x) b.2.2.val,by
    rw [map_add,embedExponent_degree,embedExponent_degree,b.2.1.property,b.2.2.property,
      Nat.add_sub_of_le (Nat.le_of_lt_succ b.1.isLt)]⟩
  left_inv b := Subtype.ext (embedExponent_partition p b.val)
  right_inv b := by
    rcases b with ⟨k,u,w⟩
    have hU : (embedExponent p u.val + embedExponent (fun x => ¬p x) w.val).subtypeDomain p = u.val := by
      ext x
      rw [Finsupp.subtypeDomain_apply,Finsupp.add_apply,embedExponent_apply _ _ _ x.property,
        embedExponent_apply_zero (fun x => ¬p x) _ _ (not_not_intro x.property),add_zero]
    have hW : (embedExponent p u.val + embedExponent (fun x => ¬p x) w.val).subtypeDomain (fun x => ¬p x) = w.val := by
      ext x
      rw [Finsupp.subtypeDomain_apply,Finsupp.add_apply,embedExponent_apply_zero _ _ _ x.property,
        embedExponent_apply (fun x => ¬p x) _ _ x.property,zero_add]
    exact splitSigma_ext (Fin.ext ((congrArg Finsupp.degree hU).trans u.property)) hU hW

theorem completeWeight_monomial_eq_degreeExponent {σ : Type*} [Fintype A]
    (m : A → σ →₀ ℕ) (n : ℕ) :
    completeWeight (fun x => (monomial (m x) 1 : MvPolynomial σ ℤ)) n =
      ∑ b : DegreeExponent A n, monomial (b.val.sum fun c k => k • m c) 1 := by
  rw [completeWeight_eq_sum_degreeExponent]
  refine sum_congr rfl (fun b _ => ?_)
  simp only [Finsupp.prod,monomial_pow,one_pow,← monomial_sum_one,Finsupp.sum]

end
end Foulkes.FixedScale.Parts
