import Foulkes.Highest.Triangular

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {r n d : ℕ} {l : Fin r → ℕ}

/-- The colour content of one row in a rectangular word. -/
def blockRowContent (w : ContentColourings (Fin n × Fin d) (Fin r) l) (i : Fin n) : Fin r → ℕ :=
  colouringContent (fun j : Fin d => w.val (i, j))

/-- Encode a rectangular word by the product of the variables indexed by its row contents. -/
def blockMonomial (w : ContentColourings (Fin n × Fin d) (Fin r) l) :
    MvPolynomial (Fin r → ℕ) ℂ :=
  ∏ i : Fin n, X (blockRowContent w i)

def blockCode (n d : ℕ) (l : Fin r → ℕ) :
    (ContentColourings (Fin n × Fin d) (Fin r) l →₀ ℂ) →ₗ[ℂ] MvPolynomial (Fin r → ℕ) ℂ :=
  Finsupp.linearCombination ℂ blockMonomial

@[simp] theorem blockCode_single (w : ContentColourings (Fin n × Fin d) (Fin r) l) (c : ℂ) :
    blockCode n d l (Finsupp.single w c) = c • blockMonomial w :=
  Finsupp.linearCombination_single _ _ _

private theorem blockMonomial_smul (g : gridBlockGroup n d)
    (w : ContentColourings (Fin n × Fin d) (Fin r) l) : blockMonomial (g.val • w) = blockMonomial w := by
  revert w
  refine Subgroup.closure_induction (p := fun k _ => ∀ w, blockMonomial (k • w) = blockMonomial w)
    ?_ (by simp) ?_ ?_ g.property
  · rintro _ (⟨τ, rfl⟩ | ⟨σ, rfl⟩) w
    · unfold blockMonomial
      apply prod_congr rfl
      intro i _
      exact congrArg X (funext (colouringContent_smul (τ i) (fun j => w.val (i, j))))
    · unfold blockMonomial
      exact Equiv.prod_comp σ.symm (fun i => X (blockRowContent w i))
  · intro a b _ _ ha hb w
    rw [mul_smul, ha, hb]
  · intro a _ ha w
    have h := ha (a⁻¹ • w)
    simpa only [smul_smul, mul_inv_cancel, one_smul] using h.symm

theorem blockCode_invariant (g : gridBlockGroup n d)
    (v : ContentColourings (Fin n × Fin d) (Fin r) l →₀ ℂ) :
    blockCode n d l ((Y (Fin n × Fin d) l) g.val v) = blockCode n d l v := by
  have h : (blockCode n d l).comp ((Y (Fin n × Fin d) l) g.val) = blockCode n d l := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext
    intro c
    change blockCode n d l ((Y (Fin n × Fin d) l) g.val (Finsupp.single w c)) = _
    rw [permutationRep_single, blockCode_single]
    simp [blockMonomial_smul g]
  exact LinearMap.congr_fun h v

private def blockExponent (w : ContentColourings (Fin n × Fin d) (Fin r) l) : (Fin r → ℕ) →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (blockRowContent w i) 1

private theorem blockMonomial_eq_monomial (w : ContentColourings (Fin n × Fin d) (Fin r) l) :
    blockMonomial w = monomial (blockExponent w) 1 := by
  simp only [blockMonomial, X, ← monomial_sum_one, blockExponent]

private theorem blockExponent_apply (w : ContentColourings (Fin n × Fin d) (Fin r) l) (c : Fin r → ℕ) :
    blockExponent w c = colouringContent (blockRowContent w) c := by
  simp only [colouringContent, Nat.card_eq_fintype_card, Fintype.card_subtype, blockExponent,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]

private theorem exists_perm_of_content_eq {I C : Type} [Fintype I]
    (u v : PositionColourings I C) (h : colouringContent u = colouringContent v) :
    ∃ σ : Equiv.Perm I, ∀ i, v (σ i) = u i := by
  have hc (c : C) : Fintype.card {i // u i = c} = Fintype.card {i // v i = c} := by
    simpa only [colouringContent, Nat.card_eq_fintype_card] using congrFun h c
  let e (c : C) : {i // u i = c} ≃ {i // v i = c} := Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem exists_grid_smul_of_exponent_eq
    (w u : ContentColourings (Fin n × Fin d) (Fin r) l) (h : blockExponent w = blockExponent u) :
    ∃ g : gridBlockGroup n d, g.val • w = u := by
  have hcontent : colouringContent (blockRowContent w) = colouringContent (blockRowContent u) := by
    funext c
    rw [← blockExponent_apply, ← blockExponent_apply, h]
  obtain ⟨σ, hσ⟩ := exists_perm_of_content_eq (blockRowContent w) (blockRowContent u) hcontent
  have ht (i : Fin n) : ∃ τ : Equiv.Perm (Fin d), ∀ j, u.val (σ i, τ j) = w.val (i, j) :=
    exists_perm_of_content_eq (fun j => w.val (i, j)) (fun j => u.val (σ i, j)) (hσ i).symm
  choose τ hτ using ht
  let g : gridBlockGroup n d :=
    ⟨gridOuterPerm σ * gridInnerPerm τ, mul_mem (gridOuterPerm_mem σ) (gridInnerPerm_mem τ)⟩
  refine ⟨g, Subtype.ext ?_⟩
  funext p
  change w.val (g.val.symm p) = u.val p
  have hval (p : Fin n × Fin d) : u.val (g.val p) = w.val p := hτ p.1 p.2
  simpa only [Equiv.apply_symm_apply] using (hval (g.val.symm p)).symm

/-- The encoding is injective on block invariants. The coefficient of a word
monomial is its common orbit coefficient times the cardinality of the orbit. -/
theorem blockCode_ne_zero (v : ContentColourings (Fin n × Fin d) (Fin r) l →₀ ℂ)
    (hfix : ∀ g : gridBlockGroup n d, (Y (Fin n × Fin d) l) g.val v = v) (hv : v ≠ 0) :
    blockCode n d l v ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, v w ≠ 0 := by
    by_contra! h
    exact hv (Finsupp.ext h)
  have hv' (u) (hu : blockExponent u = blockExponent w) : v u = v w := by
    obtain ⟨g, rfl⟩ := exists_grid_smul_of_exponent_eq w u hu.symm
    have h := congrArg (fun z : _ →₀ ℂ => z (g.val • w)) (hfix g)
    change (Finsupp.mapDomain (g.val • ·) v) (g.val • w) = v (g.val • w) at h
    rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g.val)] at h
    exact h.symm
  intro hz
  have h := congrArg (fun p => p.coeff (blockExponent w)) hz
  rw [blockCode, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype v (fun u c => c • blockMonomial u) (fun _ => zero_smul _ _), coeff_sum] at h
  simp only [blockMonomial_eq_monomial, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite,
    mul_one, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  have he (u : ContentColourings (Fin n × Fin d) (Fin r) l) :
      (if blockExponent u = blockExponent w then v u else 0) =
        if blockExponent u = blockExponent w then v w else 0 := by
    split_ifs with hu
    · exact hv' u hu
    · rfl
  simp_rw [he] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  have hwmem : w ∈ univ.filter (fun u => blockExponent u = blockExponent w) := by simp
  have hc := Finset.card_pos.mpr ⟨w, hwmem⟩
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') hw) h

end
end OAI.Problem346.FiniteCharacter.Highest
