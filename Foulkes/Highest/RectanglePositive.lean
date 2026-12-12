import Foulkes.Highest.RectangleBracket
import Foulkes.Highest.BlockProduct

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset Representation

noncomputable section

variable {h a : ℕ}

private def rectangleRowEquiv (h : ℕ) : Fin h × Bool ≃ Fin (h * 2) :=
  (Equiv.prodCongr (Equiv.refl (Fin h)) finTwoEquiv.symm).trans finProdFinEquiv

private def flipColour (b : Bool) : Equiv.Perm Bool := if b then Equiv.boolNot else 1

@[simp] private theorem flipColour_false (b : Bool) : flipColour b false = b := by
  cases b <;> rfl

private def rectangleBrackets (s : Fin a → Fin h → Bool) :
    (Fin a × Bool) × Fin h ≃ Fin (h * 2) × Fin a where
  toFun p := (rectangleRowEquiv h (p.2, flipColour (s p.1.1 p.2) p.1.2), p.1.1)
  invFun p := ((p.2, (flipColour (s p.2 ((rectangleRowEquiv h).symm p.1).1)).symm
      ((rectangleRowEquiv h).symm p.1).2), ((rectangleRowEquiv h).symm p.1).1)
  left_inv := by rintro ⟨⟨j,b⟩,i⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

private def transversalSchedule (h a : ℕ) (j : Fin a) : Fin h → Bool :=
  if hj : j.val < Fintype.card (Fin h → Bool) then
    (Fintype.equivFin (Fin h → Bool)).symm ⟨j.val, hj⟩ else fun _ => false

private theorem transversalSchedule_surjective (ha : Fintype.card (Fin h → Bool) ≤ a) :
    Function.Surjective (transversalSchedule h a) := by
  intro s
  let j := Fintype.equivFin (Fin h → Bool) s
  refine ⟨⟨j.val, j.isLt.trans_le ha⟩, ?_⟩
  rw [transversalSchedule, dite_eq_left j.isLt]
  exact (Fintype.equivFin (Fin h → Bool)).symm_apply_apply s

/-- If every choice of one row in each pair sees all colours, both rows in
each pair have the same colour, and distinct pairs have distinct colours. -/
private theorem transversal_colouring_constant (C : Fin h × Bool → Fin h)
    (hC : ∀ s : Fin h → Bool, Function.Injective (fun i => C (i, s i))) :
    ∃ σ : Equiv.Perm (Fin h), ∀ i b, C (i, b) = σ i := by
  let σ : Equiv.Perm (Fin h) := Equiv.ofBijective (fun i => C (i, false))
    (Finite.injective_iff_bijective.1 (hC fun _ => false))
  refine ⟨σ, fun i b => ?_⟩
  obtain ⟨j, hj⟩ := σ.surjective (C (i, b))
  change C (j, false) = C (i, b) at hj
  have he : j = i := by
    by_contra hne
    apply hne
    apply hC (fun k => if k = i then b else false)
    simp [hne, hj]
  simpa [he, σ] using hj.symm

private theorem gridPerm_rows (g : gridBlockGroup (h * 2) a) :
    ∃ σ : Equiv.Perm (Fin (h * 2)), ∀ p, (g.val p).1 = σ p.1 := by
  refine Subgroup.closure_induction (p := fun g _ => ∃ σ : Equiv.Perm (Fin (h * 2)),
    ∀ p, (g p).1 = σ p.1) ?_ ?_ ?_ ?_ g.property
  · rintro _ (⟨τ, rfl⟩ | ⟨σ, rfl⟩)
    · exact ⟨1, fun _ => rfl⟩
    · exact ⟨σ, fun _ => rfl⟩
  · exact ⟨1, fun _ => rfl⟩
  · rintro g k _ _ ⟨σ,hσ⟩ ⟨τ,hτ⟩
    exact ⟨σ * τ, fun p => (hσ (k p)).trans (congrArg σ (hτ p))⟩
  · rintro g _ ⟨σ,hσ⟩
    refine ⟨σ.symm, fun p => ?_⟩
    apply σ.injective
    change σ (g.symm p).1 = σ (σ.symm p.1)
    simpa only [Equiv.apply_symm_apply] using (hσ (g.symm p)).symm

private def rectangleTestWord (h a : ℕ) : Word (Fin (h * 2) × Fin a) (fun _ : Fin h => 2 * a) :=
  ⟨fun p => ((rectangleRowEquiv h).symm p.1).1, by
    intro i
    rw [content_count, ← Equiv.sum_comp
      (Equiv.prodCongr (rectangleRowEquiv h) (Equiv.refl (Fin a)))
      (fun p : Fin (h * 2) × Fin a => if ((rectangleRowEquiv h).symm p.1).1 = i then (1 : ℕ) else 0)]
    simp only [Equiv.prodCongr_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [Nat.mul_comm]⟩

private theorem rectangle_coefficient_zero_or_one (ha : Fintype.card (Fin h → Bool) ≤ a)
    (w : Word (Fin (h * 2) × Fin a) (fun _ : Fin h => 2 * a))
    (C : Fin h × Bool → Fin h) (hw : ∀ u j, w.val (rectangleRowEquiv h u, j) = C u) :
    bracketProduct (rectangleBrackets (transversalSchedule h a)) _ w = 0 ∨
      bracketProduct (rectangleBrackets (transversalSchedule h a)) _ w = 1 := by
  simp only [bracketProduct_apply, rectangleBrackets, Equiv.coe_fn_mk, hw]
  by_cases hzero : ∃ b : Fin a × Bool,
      columnValue (fun i => C (i, flipColour (transversalSchedule h a b.1 i) b.2)) = 0
  · obtain ⟨b,hb⟩ := hzero
    exact Or.inl (prod_eq_zero (mem_univ b) hb)
  · push Not at hzero
    have hC (s : Fin h → Bool) : Function.Injective (fun i => C (i, s i)) := by
      obtain ⟨j, rfl⟩ := transversalSchedule_surjective ha s
      have hj := hzero (j, false)
      simp only [flipColour_false] at hj
      exact (not_not.mp (mt (columnValue_eq_zero_iff _).2 hj)).1
    obtain ⟨σ,hσ⟩ := transversal_colouring_constant C hC
    simp_rw [hσ]
    right
    rw [Fintype.prod_prod_type]
    apply prod_eq_one
    intro j _
    rw [Fintype.prod_bool]
    exact columnValue_mul_self _ σ.bijective

private theorem rectangleTestWord_coeff (h a : ℕ) :
    bracketProduct (rectangleBrackets (transversalSchedule h a)) _ (rectangleTestWord h a) = 1 := by
  rw [bracketProduct_apply]
  apply prod_eq_one
  intro b _
  have hc : columnValue (id : Fin h → Fin h) = 1 := by
    change columnValue (Equiv.refl (Fin h)) = 1
    rw [columnValue_perm, Equiv.Perm.sign_refl]
    simp
  have he : (fun i => (rectangleTestWord h a).val
      (rectangleBrackets (transversalSchedule h a) (b, i))) = id := by
    funext i
    change ((rectangleRowEquiv h).symm
      (rectangleRowEquiv h (i, flipColour (transversalSchedule h a b.1 i) b.2))).1 = i
    rw [Equiv.symm_apply_apply]
  rw [he, hc]

/-- A fixed height admits positive rectangular multiplicities in all sufficiently
large inner degrees, with two copies of each colour in the outer rectangle. -/
theorem schurMultiplicity_rectangle_pos (h a : ℕ) (ha : Fintype.card (Fin h → Bool) ≤ a) :
    0 < schurMultiplicity (h * 2) a (fun _ : Fin h => 2 * a) := by
  let l : Fin h → ℕ := fun _ => 2 * a
  let v := bracketProduct (rectangleBrackets (transversalSchedule h a)) l
  have hv : v ∈ (space (Fin (h * 2) × Fin a) l).toSubmodule := by
    apply bracketProduct_mem
    intro i
    simp [l, Nat.mul_comm]
  let avg := blockAverage (h * 2) a l v
  have hmem : avg ∈ (space (Fin (h * 2) × Fin a) l).toSubmodule := by
    change blockAverage (h * 2) a l v ∈ _
    rw [blockAverage_apply]
    exact Submodule.sum_mem _ (fun g _ => (space _ l).apply_mem_toSubmodule g.val hv)
  let w := rectangleTestWord h a
  have hg (g : gridBlockGroup (h * 2) a) : Y (Fin (h * 2) × Fin a) l g.val v w =
      v (g.val⁻¹ • w) := by
    simpa only [smul_inv_smul] using Y_apply g.val v (g.val⁻¹ • w)
  have hterms (g : gridBlockGroup (h * 2) a) : v (g.val⁻¹ • w) = 0 ∨ v (g.val⁻¹ • w) = 1 := by
    obtain ⟨σ,hσ⟩ := gridPerm_rows g
    let C (p : Fin h × Bool) := ((rectangleRowEquiv h).symm (σ (rectangleRowEquiv h p))).1
    apply rectangle_coefficient_zero_or_one ha (g.val⁻¹ • w) C
    intro p j
    change ((rectangleRowEquiv h).symm ((g.val (rectangleRowEquiv h p, j)).1)).1 = C p
    rw [hσ]
  have hpos : 0 < (avg w).re := by
    change 0 < (blockAverage (h * 2) a l v w).re
    rw [blockAverage_apply, Finsupp.finsetSum_apply, Complex.re_sum]
    simp_rw [hg]
    apply sum_pos'
    · intro g _
      rcases hterms g with hg | hg <;> simp [hg]
    · refine ⟨1, mem_univ _, ?_⟩
      simp only [Subgroup.coe_one, inv_one, one_smul]
      change 0 < (bracketProduct (rectangleBrackets (transversalSchedule h a)) l
        (rectangleTestWord h a)).re
      rw [rectangleTestWord_coeff]
      simp
  have hne : avg ≠ 0 := by
    intro hz
    simp [hz] at hpos
  let u : vectors (h * 2) a l := ⟨⟨avg, hmem⟩, fun g => Subtype.ext (blockAverage_fixed v g)⟩
  have hu : u ≠ 0 := fun he => hne (congrArg (fun u : vectors (h * 2) a l => u.val.val) he)
  change 0 < schurMultiplicity (h * 2) a l
  rw [schur_finrank _ _ l (fun _ _ _ => le_rfl) (by simp [l, Nat.mul_assoc])]
  exact_mod_cast (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨u, hu⟩)

/-- A size threshold uniform over heights up to `H`. -/
theorem schurMultiplicity_rectangle_pos_uniform {h H a : ℕ} (hh : h ≤ H) (ha : 2 ^ H ≤ a) :
    0 < schurMultiplicity (h * 2) a (fun _ : Fin h => 2 * a) := by
  apply schurMultiplicity_rectangle_pos h a
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact (Nat.pow_le_pow_right (by decide) hh).trans ha

theorem eventually_schurMultiplicity_rectangle_pos (h : ℕ) :
    ∃ c > 0, ∀ᶠ a : ℕ in Filter.atTop,
      0 < schurMultiplicity (h * c) a (fun _ : Fin h => c * a) := by
  refine ⟨2, by decide, ?_⟩
  exact (Filter.eventually_ge_atTop (Fintype.card (Fin h → Bool))).mono
    (schurMultiplicity_rectangle_pos h)

end
end OAI.Problem346.FiniteCharacter.Highest
