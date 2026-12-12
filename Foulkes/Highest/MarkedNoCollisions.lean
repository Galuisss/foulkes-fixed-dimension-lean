import Foulkes.Highest.MarkedRecolour

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset Representation

noncomputable section

variable {a b r : ℕ} {l : Fin r → ℕ}

private def pushedContent (π : Fin r → Fin r) (l : Fin r → ℕ) (j : Fin r) : ℕ :=
  ∑ i, if π i = j then l i else 0

private theorem pushedContent_refines (π : Fin r → Fin r) (l : Fin r → ℕ) :
    ContentRefines π l (pushedContent π l) := by
  intro j
  unfold pushedContent
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

private theorem sum_pushedContent (π : Fin r → Fin r) (l f : Fin r → ℕ) :
    (∑ j, f j * pushedContent π l j) = ∑ i, f (π i) * l i := by
  simp only [pushedContent, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (π i)]
  · simp
  · intro j _ hne; simp [Ne.symm hne]
  · simp

private def mergeLinear {I : Type} [Fintype I] (π : Fin r → Fin r) (l : Fin r → ℕ) :
    IntertwiningMap (Y I l) (Y I (pushedContent π l)) where
  toLinearMap := Finsupp.lmapDomain ℂ ℂ (mergeWord (pushedContent_refines π l))
  isIntertwining' g := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext
    intro c
    simp [Y, youngPermutationRep, Finsupp.lmapDomain_apply]

private theorem eq_of_singleton_colour {I : Type} [Fintype I] (w : Word I l)
    {c : Fin r} (hc : l c = 1) {p z : I} (hp : w.val p = c) (hz : w.val z = c) : p = z := by
  have hcard : Fintype.card {p : I // w.val p = c} = 1 := by
    simpa only [colouringContent,Nat.card_eq_fintype_card] using (w.property c).trans hc
  have hsub := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  exact congrArg Subtype.val (hsub.elim ⟨p,hp⟩ ⟨z,hz⟩)

private theorem grid_swap_mem (i : Fin a) (j k : Fin b) :
    Equiv.swap (i,j) (i,k) ∈ gridBlockGroup a b := by
  let τ (i' : Fin a) : Equiv.Perm (Fin b) := if i' = i then Equiv.swap j k else 1
  have he : gridInnerPerm τ = Equiv.swap (i,j) (i,k) := by
    ext p : 1
    obtain ⟨i',j'⟩ := p
    by_cases hi : i' = i
    · subst i'; by_cases hj : j' = j <;> by_cases hk : j' = k <;>
        simp [τ, Equiv.swap_apply_def, hj, hk]
    · simp [τ, Equiv.swap_apply_def, hi]
  rw [← he]
  exact gridInnerPerm_mem τ

private theorem highest_row_coeff_zero_of_lt {x y : Fin r} (hxy : x < y)
    (hx : l x = 1) (hy : l y = 1) (v : Words (Fin a × Fin b) l)
    (hhigh : v ∈ (space (Fin a × Fin b) l).toSubmodule)
    (hfix : ∀ g : gridBlockGroup a b, Y (Fin a × Fin b) l g.val v = v)
    (w : Word (Fin a × Fin b) l) (i : Fin a) (j k : Fin b)
    (hj : w.val (i,j) = x) (hk : w.val (i,k) = y) : v w = 0 := by
  let π (z : Fin r) := if z = y then x else z
  let p := (i,j)
  let t := (i,k)
  have hp : w.val p = x := hj
  have ht : w.val t = y := hk
  have hpt : p ≠ t := fun h => hxy.ne (hp.symm.trans (h ▸ ht))
  have hdeg : (∑ i, pushedContent π l i) = ∑ i, l i := by
    simpa only [one_mul] using sum_pushedContent π l (fun _ => 1)
  have hlevel : level (pushedContent π l) < level l := by
    unfold level
    rw [sum_pushedContent]
    apply sum_lt_sum
    · intro z _
      by_cases hz : z = y
      · subst z
        simpa [π,hy] using hxy.le
      · simp [π,hz]
    · exact ⟨y,mem_univ _,by simpa [π,hy] using hxy⟩
  let hmerge := pushedContent_refines π l
  have hzero := hhigh (pushedContent π l) hdeg hlevel (mergeLinear π l)
  have hsum : (∑ u ∈ v.support with mergeWord hmerge u = mergeWord hmerge w, v u) = 0 := by
    have he := congrArg (fun z : Words (Fin a × Fin b) (pushedContent π l) => z (mergeWord hmerge w)) hzero
    change (Finsupp.mapDomain (mergeWord hmerge) v) (mergeWord hmerge w) = 0 at he
    rw [Finsupp.mapDomain_apply_eq_sum] at he
    exact he
  have hcoeff (u : Word (Fin a × Fin b) l) (hu : mergeWord hmerge u = mergeWord hmerge w) :
      v u = v w := by
    have hc (s : Fin a × Fin b) : π (u.val s) = π (w.val s) :=
      congrArg (fun z : Word (Fin a × Fin b) (pushedContent π l) => z.val s) hu
    have hoff (s : Fin a × Fin b) (hsp : s ≠ p) (hst : s ≠ t) : u.val s = w.val s := by
      have hnx : w.val s ≠ x := fun h => hsp (eq_of_singleton_colour w hx h hp)
      have hny : w.val s ≠ y := fun h => hst (eq_of_singleton_colour w hy h ht)
      have he := hc s
      by_cases hs : u.val s = y
      · have hs' : x = w.val s := by simpa [π,hs,hny] using he
        exact (hnx hs'.symm).elim
      · simpa [π,hs,hny] using he
    have hon (s : Fin a × Fin b) (hs : w.val s = x ∨ w.val s = y) : u.val s = x ∨ u.val s = y := by
      by_cases h : u.val s = y
      · exact Or.inr h
      · left
        rcases hs with hs | hs
        · simpa [π,h,hs,hxy.ne] using hc s
        · simpa [π,h,hs] using hc s
    rcases hon p (Or.inl hp) with hup | hup
    · have hut : u.val t = y := (hon t (Or.inr ht)).resolve_left
        (fun h => hpt (eq_of_singleton_colour u hx hup h))
      have he : u = w := by
        apply Subtype.ext
        funext s
        by_cases hsp : s = p
        · simpa [hsp,hp] using hup
        by_cases hst : s = t
        · simpa [hst,ht] using hut
        exact hoff s hsp hst
      rw [he]
    · have hut : u.val t = x := (hon t (Or.inr ht)).resolve_right
        (fun h => hpt (eq_of_singleton_colour u hy hup h))
      let g : gridBlockGroup a b := ⟨Equiv.swap p t,grid_swap_mem i j k⟩
      have he : g.val • w = u := by
        apply Subtype.ext
        funext s
        change w.val ((Equiv.swap p t).symm s) = u.val s
        rw [Equiv.symm_swap, Equiv.swap_apply_def]
        by_cases hsp : s = p
        · simp [hsp,ht,hup]
        by_cases hst : s = t
        · simp [Ne.symm hpt,hst,hp,hut]
        simp [hsp,hst,hoff s hsp hst]
      have h := congrArg (fun z : Words (Fin a × Fin b) l => z (g.val • w)) (hfix g)
      rw [Y_apply, he] at h
      exact h.symm
  by_contra hn
  have he : (∑ u ∈ v.support with mergeWord hmerge u = mergeWord hmerge w, v u) =
      ∑ u ∈ v.support with mergeWord hmerge u = mergeWord hmerge w, v w := by
    apply sum_congr rfl
    intro u hu
    exact hcoeff u (mem_filter.1 hu).2
  rw [he, sum_const, nsmul_eq_mul] at hsum
  have hm : w ∈ v.support.filter (fun u => mergeWord hmerge u = mergeWord hmerge w) := by
    simp [Finsupp.mem_support_iff, hn]
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.2 ⟨w,hm⟩).ne') hn) hsum

/-- Two singleton colours cannot occur in one row of a word with nonzero
coefficient in a row-invariant highest vector. Merging the later colour
into the earlier one lowers the level. -/
theorem highest_row_coeff_zero {x y : Fin r} (hxy : x ≠ y)
    (hx : l x = 1) (hy : l y = 1) (v : Words (Fin a × Fin b) l)
    (hhigh : v ∈ (space (Fin a × Fin b) l).toSubmodule)
    (hfix : ∀ g : gridBlockGroup a b, Y (Fin a × Fin b) l g.val v = v)
    (w : Word (Fin a × Fin b) l) (i : Fin a) (j k : Fin b)
    (hj : w.val (i,j) = x) (hk : w.val (i,k) = y) : v w = 0 := by
  obtain h | h := lt_or_gt_of_ne hxy
  · exact highest_row_coeff_zero_of_lt h hx hy v hhigh hfix w i j k hj hk
  · exact highest_row_coeff_zero_of_lt h hy hx v hhigh hfix w i k j hk hj

end
end OAI.Problem346.FiniteCharacter.Highest
