import Foulkes.Parts.TranslationPolynomialCode
import Foulkes.Parts.LeadingProfileAssignment
import Foulkes.Parts.WordWeight
import Foulkes.Highest.BlockProduct

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}

def translationGridExponent (w : TranslationGridWord v a t) : TranslationAlphabet a t →₀ ℕ :=
  ∑ r, Finsupp.single (translationGridRow w r) 1

theorem translationGridMonomial_eq (w : TranslationGridWord v a t) :
    translationGridMonomial w = monomial (translationGridExponent w) 1 := by
  simp only [translationGridMonomial, X, ← monomial_sum_one, translationGridExponent]

theorem translationGridExponent_degree (w : TranslationGridWord v a t) :
    (translationGridExponent w).degree = v := by
  simp [translationGridExponent,Finsupp.degree_apply]

def translationExponentContent (b : TranslationAlphabet a t →₀ ℕ) : Fin (t + 1) → ℕ :=
  fun j => b.sum fun m n => n * m.val j

theorem translationGridExponent_content (w : TranslationGridWord v a t) :
    translationExponentContent (translationGridExponent w) = colouringContent w := by
  funext j
  let L : (TranslationAlphabet a t →₀ ℕ) →+ ℕ :=
    Finsupp.liftAddHom (fun m => AddMonoidHom.mulRight (m.val j))
  change L (translationGridExponent w) = _
  rw [translationGridExponent,map_sum]
  simp only [L,Finsupp.liftAddHom_apply,Finsupp.sum_single_index, map_zero, AddMonoidHom.mulRight_apply,one_mul]
  simp only [translationGridRow,localExponent,colouringContent_count]
  exact (Fintype.sum_prod_type' _).symm

theorem translationGridExponent_exists_word (b : TranslationAlphabet a t →₀ ℕ) (hb : b.degree = v) :
    ∃ w : TranslationGridWord v a t, translationGridExponent w = b := by
  obtain ⟨row,hrow⟩ := exists_word_of_counts v b (by rwa [← Finsupp.degree_eq_sum])
  have hall (r : Fin v) : ∃ w : Fin a → Fin (t + 1), localExponent w = row r := by
    obtain ⟨w,hw⟩ := exists_word_of_counts a (row r).val (mem_piAntidiag.1 (row r).property).1
    exact ⟨w,Subtype.ext (funext hw)⟩
  choose w hw using hall
  let u : TranslationGridWord v a t := fun p => w p.1 p.2
  have hlocal (r : Fin v) : translationGridRow u r = row r := hw r
  refine ⟨u,Finsupp.ext fun m => ?_⟩
  simp only [translationGridExponent,Finsupp.finsetSum_apply,hlocal,Finsupp.single_apply]
  rw [← hrow m,colouringContent_count]
  apply sum_congr rfl
  intro r _
  by_cases h : row r = m <;> simp [h]

private theorem translationGridCode_permutation (g : gridBlockGroup v a)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    translationGridCode (wordEuclideanPerm g.val z) = translationGridCode z := by
  rw [translationGridCode_apply,translationGridCode_apply]
  simp only [wordEuclideanPerm_apply]
  rw [← Equiv.sum_comp (MulAction.toPerm g.val) (fun w : TranslationGridWord v a t =>
    z (g.val⁻¹ • w) • translationGridMonomial w)]
  apply sum_congr rfl
  intro w _
  change z (g.val⁻¹ • (g.val • w)) • translationGridMonomial (g.val • w) = _
  rw [inv_smul_smul]
  obtain ⟨σ,τ,h⟩ := grid_block_decompose g
  have hRow (r : Fin v) :
      translationGridRow (g.val • w) r = translationGridRow w (σ.symm r) := by
    apply Subtype.ext
    unfold translationGridRow localExponent
    change colouringContent (fun p : Fin a => w (g.val.symm (r,p))) =
      colouringContent (fun p : Fin a => w (σ.symm r,p))
    rw [h]
    exact funext (colouringContent_smul (τ r) (fun p : Fin a => w (σ.symm r,p)))
  simp only [translationGridMonomial,hRow]
  exact congrArg (z w • ·) (Equiv.prod_comp σ.symm (fun r => X (translationGridRow w r)))

theorem translationGridCode_monomial_preimage (b : TranslationAlphabet a t →₀ ℕ) (hb : b.degree = v) :
    ∃ z : WordEuclidean (Fin v × Fin a) (t + 1),
      translationGridCode z = monomial b 1 ∧
      (∀ g : gridBlockGroup v a, wordEuclideanPerm g.val z = z) ∧
      ∀ w, z w ≠ 0 → colouringContent w = translationExponentContent b := by
  obtain ⟨w,hw⟩ := translationGridExponent_exists_word b hb
  let z₀ : WordEuclidean (Fin v × Fin a) (t + 1) :=
    PiLp.single (β := fun _ : TranslationGridWord v a t => ℂ) 2 w 1
  let G := gridBlockGroup v a
  let z := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, wordEuclideanPerm g.val z₀
  have hz₀ : translationGridCode z₀ = monomial b 1 := by
    rw [translationGridCode_apply,sum_eq_single w]
    · rw [PiLp.single_eq_same,one_smul,translationGridMonomial_eq,hw]
    · intro w' _ hw'
      rw [PiLp.single_eq_of_ne _ hw',zero_smul]
    · simp
  refine ⟨z,?_,?_,?_⟩
  · change translationGridCode ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, wordEuclideanPerm g.val z₀) = _
    rw [map_smul,map_sum]
    simp only [translationGridCode_permutation,hz₀,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero),one_smul]
  · intro g
    change wordEuclideanPerm g.val ((Fintype.card G : ℂ)⁻¹ • ∑ h : G, wordEuclideanPerm h.val z₀) = _
    rw [map_smul,map_sum]
    congr 1
    have hmul (h : G) : wordEuclideanPerm g.val (wordEuclideanPerm h.val z₀) =
        wordEuclideanPerm (g * h).val z₀ := by
      apply PiLp.ext
      intro u
      simp only [wordEuclideanPerm_apply,Subgroup.coe_mul,mul_inv_rev,mul_smul]
    simp only [hmul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => wordEuclideanPerm h.val z₀)
  · intro u hu
    by_contra h
    apply hu
    change ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, wordEuclideanPerm g.val z₀) u = 0
    rw [PiLp.smul_apply,WithLp.ofLp_sum,Finset.sum_apply]
    suffices (∑ g : G, wordEuclideanPerm g.val z₀ u) = 0 by rw [this,smul_zero]
    apply sum_eq_zero
    intro g _
    rw [wordEuclideanPerm_apply]
    have he : g.val⁻¹ • u ≠ w := by
      intro he
      apply h
      rw [← hw,translationGridExponent_content,← he,funext (colouringContent_smul g.val⁻¹ u)]
    exact PiLp.single_eq_of_ne _ he _

private theorem rename_translationGridMonomial (l : Fin (t + 1) → ℕ)
    (w : ContentColourings (Fin v × Fin a) (Fin (t + 1)) l) :
    rename Subtype.val (translationGridMonomial w.val) = blockMonomial w := by
  simp [translationGridMonomial,blockMonomial,blockRowContent,translationGridRow,localExponent]

/-- Restricting the translated polynomial code to a content agrees with the block code. -/
theorem rename_translationGridCode (l : Fin (t + 1) → ℕ)
    (z : WordEuclidean (Fin v × Fin a) (t + 1))
    (hWeight : ∀ w, z w ≠ 0 → colouringContent w = l) :
    rename Subtype.val (translationGridCode z) = blockCode v a l (wordContentVector l z) := by
  rw [translationGridCode_apply,map_sum]
  simp only [map_smul]
  let F (w : TranslationGridWord v a t) := z w • rename Subtype.val (translationGridMonomial w)
  change (∑ w, F w) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => colouringContent w = l) F]
  have h0 : (∑ w : {w : TranslationGridWord v a t // colouringContent w ≠ l}, F w.val) = 0 := by
    apply sum_eq_zero
    intro w _
    change z w.val • rename Subtype.val (translationGridMonomial w.val) = 0
    rw [show z w.val = 0 from by by_contra h; exact w.property (hWeight w.val h),zero_smul]
  rw [h0,add_zero]
  let e : {w : TranslationGridWord v a t // colouringContent w = l} ≃
      ContentColourings (Fin v × Fin a) (Fin (t + 1)) l :=
    ⟨fun w => ⟨w.val,congrFun w.property⟩,fun w => ⟨w.val,funext w.property⟩,fun _ => rfl,fun _ => rfl⟩
  have he := Fintype.sum_equiv e (fun w => F w.val) (fun w => z w.val • blockMonomial w)
    (fun w => by
      change z (e w).val • rename Subtype.val (translationGridMonomial (e w).val) = _
      rw [rename_translationGridMonomial])
  rw [he]
  rw [blockCode,Finsupp.linearCombination_apply]
  exact (Finsupp.sum_fintype (wordContentVector l z)
    (fun (w : ContentColourings (Fin v × Fin a) (Fin (t + 1)) l) (c : ℂ) => c • blockMonomial w)
    (fun _ => zero_smul _ _)).symm

theorem translationGridCode_eq_zero_of_weight (l : Fin (t + 1) → ℕ)
    (z : WordEuclidean (Fin v × Fin a) (t + 1))
    (hWeight : ∀ w, z w ≠ 0 → colouringContent w = l)
    (hFixed : ∀ g : gridBlockGroup v a, wordEuclideanPerm g.val z = z)
    (hz : translationGridCode z = 0) :
    z = 0 := by
  have hCv : wordContentVector l z = 0 := by
    by_contra he
    have h := blockCode_ne_zero (wordContentVector l z)
      (wordContentVector_fixed (gridBlockGroup v a) z l hFixed) he
    rw [← rename_translationGridCode l z hWeight,hz,map_zero] at h
    exact h rfl
  apply PiLp.ext
  intro w
  by_contra he
  let u : ContentColourings (Fin v × Fin a) (Fin (t + 1)) l := ⟨w,congrFun (hWeight w he)⟩
  exact he (congrArg (fun q : (ContentColourings (Fin v × Fin a) (Fin (t + 1)) l →₀ ℂ) => q u) hCv)

theorem translationGridCode_eq_of_weight (l : Fin (t + 1) → ℕ)
    (y z : WordEuclidean (Fin v × Fin a) (t + 1))
    (hY : ∀ w, y w ≠ 0 → colouringContent w = l)
    (hZ : ∀ w, z w ≠ 0 → colouringContent w = l)
    (hy : ∀ g : gridBlockGroup v a, wordEuclideanPerm g.val y = y)
    (hz : ∀ g : gridBlockGroup v a, wordEuclideanPerm g.val z = z)
    (he : translationGridCode y = translationGridCode z) : y = z := by
  apply sub_eq_zero.1
  apply translationGridCode_eq_zero_of_weight l
  · intro w hw
    by_contra hn
    have h0 : y w = 0 := by by_contra h; exact hn (hY w h)
    have h1 : z w = 0 := by by_contra h; exact hn (hZ w h)
    exact hw (by rw [PiLp.sub_apply,h0,h1,sub_zero])
  · intro g
    rw [map_sub,hy,hz]
  · rw [map_sub,he,sub_self]

theorem translationGridCode_preimage (p : TranslationPolynomial a t) (l : Fin (t + 1) → ℕ)
    (hp : ∀ b ∈ p.support, b.degree = v ∧ translationExponentContent b = l) :
    ∃ z : WordEuclidean (Fin v × Fin a) (t + 1), translationGridCode z = p ∧
      (∀ g : gridBlockGroup v a, wordEuclideanPerm g.val z = z) ∧
      ∀ w, z w ≠ 0 → colouringContent w = l := by
  classical
  have h (b : p.support) := translationGridCode_monomial_preimage b.val (hp b.val b.property).1
  choose z hz using h
  let Z := ∑ b : p.support, p.coeff b.val • z b
  refine ⟨Z,?_,?_,?_⟩
  · change translationGridCode (∑ b : p.support, p.coeff b.val • z b) = p
    rw [map_sum]
    simp only [map_smul,(hz _).1]
    calc
      _ = ∑ b : p.support, monomial b.val (p.coeff b.val) := by
        apply sum_congr rfl
        intro b _
        rw [smul_monomial, smul_eq_mul, mul_one]
      _ = p := (sum_coe_sort p.support (fun b => monomial b (p.coeff b))).trans p.as_sum.symm
  · intro g
    change wordEuclideanPerm g.val (∑ b : p.support, p.coeff b.val • z b) = _
    simp only [map_sum,map_smul,fun b : p.support => (hz b).2.1 g]
    rfl
  · intro w hw
    by_contra he
    apply hw
    change (∑ b : p.support, p.coeff b.val • z b) w = 0
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    apply sum_eq_zero
    intro b _
    have h0 : z b w = 0 := by
      by_contra h0'
      exact he (((hz b).2.2 w h0').trans (hp b.val b.property).2)
    simp [PiLp.smul_apply,h0]

end
end Foulkes.FixedScale.Parts
