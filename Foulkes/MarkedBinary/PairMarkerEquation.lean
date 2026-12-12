import Foulkes.MarkedBinary.Variation
import Foulkes.MarkedBinary.ZeroMarkers
import Foulkes.MarkedBinary.GradientReduction
import Foulkes.MarkedBinary.OneMarker

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

theorem weighted_evaluation_pencil {σ : Type*} (w : σ → ℕ) {n : ℕ}
    (F : MvPolynomial σ ℂ) (hom : F.IsWeightedHomogeneous w n) (v : σ → ℂ) :
    aeval (fun i => Polynomial.C (v i) * Polynomial.X^(w i)) F =
      Polynomial.C (eval v F) * Polynomial.X^n := by
  rw [← F.support_sum_monomial_coeff]
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hw := hom (mem_support_iff.mp hd)
  simp only [monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow, aeval_C, aeval_X, eval_C, eval_X,
    mul_pow, ← pow_mul]
  have he : (∑ i ∈ d.support, w i * d i) = n := by
    simpa only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,mul_comm] using hw
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,mul_assoc]
  rfl

private theorem eval_eq_of_agree_vars {σ : Type*} {F : MvPolynomial σ ℂ} {v w : σ → ℂ}
    (hh : ∀ i ∈ F.vars, v i=w i) : eval v F = eval w F :=
  eval₂Hom_congr' rfl (fun i hi _ => hh i hi) rfl

private theorem aeval_eq_of_agree_vars {σ R : Type*} [CommRing R] [Algebra ℂ R]
    {F : MvPolynomial σ ℂ} {v w : σ → R} (hh : ∀ i ∈ F.vars, v i=w i) :
    aeval v F = aeval w F :=
  eval₂Hom_congr' rfl (fun i hi _ => hh i hi) rfl

private abbrev PairForm := MvPolynomial (FormLetter 2) ℂ

private def binaryPart (A : Binary) : PairForm := rename Sum.inl A

private def z (j : Fin 2) : PairForm := X (Sum.inr j)

private def pairPart (D : Binary) : PairForm := z 0 * z 1 * binaryPart D

/-- At a binary form (A), the part of the coefficient gradient pointing into
the slot containing both markers is linear in its binary argument (D). -/
def jointMarkerForm (F : Equation 2) (A D : Binary) : ℂ :=
  ∑ d ∈ F.vars, (pairPart D).coeff d * eval (fun r => (binaryPart A).coeff r) (pderiv d F)

private theorem binaryPart_coeff_zero {A : Binary} {d : FormIndex 2}
    (h : Fin 2) (hn : d (.inr h) ≠ 0) : (binaryPart A).coeff d = 0 := by
  apply coeff_rename_eq_zero
  intro u hu
  have h := Finsupp.mapDomain_of_notMem_range u (Sum.inr h) (by simp : Sum.inr h ∉ Set.range (Sum.inl : Fin 2 → FormLetter 2))
  exact (hn (hu ▸ h)).elim

private theorem pairPart_coeff_zero {D : Binary} {d : FormIndex 2}
    (hn : d (.inr 0) = 0) : (pairPart D).coeff d = 0 := by
  simp only [pairPart,z,mul_assoc,coeff_X_mul',Finsupp.mem_support_iff,hn,ne_eq,not_true_eq_false,ite_false]

/-- If the first marked coefficients vanish, evaluation is the joint-marker
part of the gradient at the binary coefficient vector. -/
theorem evaluation_eq_jointMarkerForm (F : Equation 2) (A D : Binary)
    (hom : F.IsWeightedHomogeneous (coefficientMarkerWeight 0) 1) :
    eval (fun d => (binaryPart A + pairPart D).coeff d) F = jointMarkerForm F A D := by
  let P (d : FormIndex 2) := (binaryPart A).coeff d
  let U (d : FormIndex 2) := (pairPart D).coeff d
  let v (d : FormIndex 2) := (binaryPart A + pairPart D).coeff d
  have hpoint (d : FormIndex 2) (hd : d ∈ F.vars) :
      Polynomial.C (v d) * Polynomial.X^(coefficientMarkerWeight 0 d) =
        Polynomial.C (P d) + Polynomial.X * Polynomial.C (U d) := by
    have hsmall := exponent_squarefree_at F hom d hd
    by_cases hzero : d (.inr 0) = 0
    · simp only [v,P,U,coefficientMarkerWeight,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
        pairPart_coeff_zero hzero,hzero,add_zero,pow_zero,mul_one,map_zero,mul_zero]
    · have hone : d (.inr 0) = 1 := by omega
      simp only [v,P,U,coefficientMarkerWeight,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
        binaryPart_coeff_zero 0 hzero,hone,zero_add,pow_one,map_zero]
      exact mul_comm _ _
  have he := weighted_evaluation_pencil (coefficientMarkerWeight 0) F hom v
  have hh : aeval (fun d => Polynomial.C (v d) * Polynomial.X^(coefficientMarkerWeight 0 d)) F =
      aeval (fun d => Polynomial.C (P d) + Polynomial.X * Polynomial.C (U d)) F :=
    aeval_eq_of_agree_vars hpoint
  rw [hh] at he
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff 1) he
  simpa only [first_variation,jointMarkerForm,P,U,v,aeval_eq_eval,pow_one,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_one,mul_one] using hc.symm

private theorem markSquare_coeff_zero (j : Fin 2) (H : Binary) (d : FormIndex 2)
    (hd : d (.inr j) ≤ 1) : ((z j)^2 * binaryPart H).coeff d = 0 := by
  simp only [z,X_pow_eq_monomial,coeff_monomial_mul']
  have hn : ¬ Finsupp.single (Sum.inr j : FormLetter 2) 2 ≤ d := by
    intro h
    have ht := h (Sum.inr j)
    simp only [Finsupp.single_eq_same] at ht
    omega
  simp [hn]

/-- Squaring the binary factor and inserting opposite marked perturbations
leaves only the coefficient with both markers. -/
theorem opposite_markers_eval (F : Equation 2) (l H : Binary)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1) :
    eval (fun d => ((binaryPart l + (z 0 + z 1)) *
        (binaryPart l - (z 0 + z 1)) * binaryPart H).coeff d) F =
      jointMarkerForm F (l^2 * H) ((-2:ℂ) • H) := by
  have hprod : (binaryPart l + (z 0 + z 1)) * (binaryPart l - (z 0 + z 1)) * binaryPart H =
      (binaryPart (l^2*H) + pairPart ((-2:ℂ) • H)) -
        ((z 0)^2 * binaryPart H + (z 1)^2 * binaryPart H) := by
    simp only [pairPart,binaryPart,map_mul,map_pow,smul_eq_C_mul,map_neg,map_ofNat]
    ring
  rw [← evaluation_eq_jointMarkerForm F _ _ (marked 0)]
  apply eval_eq_of_agree_vars
  intro d hd
  rw [hprod]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [markSquare_coeff_zero 0 H d (exponent_squarefree_at F (marked 0) d hd),
    markSquare_coeff_zero 1 H d (exponent_squarefree_at F (marked 1) d hd), zero_add,sub_zero]

theorem jointMarkerForm_add (F : Equation 2) (A D E : Binary) :
    jointMarkerForm F A (D+E) = jointMarkerForm F A D + jointMarkerForm F A E := by
  simp only [jointMarkerForm,pairPart,binaryPart,map_add,mul_add,AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,add_mul,Finset.sum_add_distrib]

theorem jointMarkerForm_zero (F : Equation 2) (A : Binary) : jointMarkerForm F A 0 = 0 := by
  simp [jointMarkerForm,pairPart,binaryPart]

private theorem eval_split_zero {b q : ℕ} (F : Equation q)
    (split : aeval (formalCoefficients b q) F = 0) (v : Fin b → FormLetter q → ℂ) :
    eval (fun d => (∏ i, ∑ j, C (v i j) * X j).coeff d) F = 0 := by
  let w : FactorVariable b q → ℂ := Sum.elim (fun p => v p.1 (.inl p.2)) (fun p => v p.1 (.inr p.2))
  have hw (i : Fin b) (j : FormLetter q) : w (factorOccurrence i j) = v i j := by cases j <;> rfl
  have hz := congrArg (eval w) split
  have he : (eval w).comp (aeval (formalCoefficients b q)).toRingHom =
      eval (fun d => (∏ i, ∑ j, C (v i j) * X j).coeff d) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro d
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,eval_X,
        formalCoefficients_eval,hw]
  change ((eval w).comp (aeval (formalCoefficients b q)).toRingHom) F = 0 at hz
  rwa [he] at hz

theorem jointMarkerForm_smul (F : Equation 2) (A D : Binary) (s : ℂ) :
    jointMarkerForm F A (s • D) = s * jointMarkerForm F A D := by
  simp only [jointMarkerForm,pairPart,binaryPart,map_smul,mul_smul_comm,coeff_smul,smul_eq_mul,
    Finset.mul_sum,mul_assoc]

/-- The two opposite perturbations of a repeated binary factor force the
joint-marker form to vanish at (A=l^2 H), (D=H). -/
theorem jointMarkerForm_repeated_factor_zero {b : ℕ} (hb : 2 < b) (F : Equation 2)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (split : aeval (formalCoefficients b 2) F = 0)
    (l : Fin 2 → ℂ) (H : Binary) (hH : H.IsHomogeneous (b-2)) :
    jointMarkerForm F (binaryLinear l ^ 2 * H) H = 0 := by
  let n := b-2
  have hn : n+2=b := by dsimp [n]; omega
  have hv : 0 < n := by dsimp [n]; omega
  obtain ⟨v,hv'⟩ := exists_binary_split hv H hH
  let c : Fin (n+2) → FormLetter 2 → ℂ :=
    Fin.cases (Sum.elim l (fun _ => 1))
      (Fin.cases (Sum.elim l (fun _ => -1)) (fun j => Sum.elim (v j) (fun _ => 0)))
  have hz := eval_split_zero F (show aeval (formalCoefficients (n+2) 2) F = 0 by rwa [hn]) c
  have hlin (u : Fin 2 → ℂ) (a : ℂ) :
      (∑ j : FormLetter 2, C (Sum.elim u (fun _ => a) j) * X j : PairForm) =
        binaryPart (binaryLinear u) + C a * (z 0 + z 1) := by
    simp [Fintype.sum_sum_type,binaryPart,binaryLinear,z,Fin.sum_univ_two,mul_add]
  have hp : (∏ i : Fin (n+2), ∑ j : FormLetter 2, C (c i j)*X j : PairForm) =
      (binaryPart (binaryLinear l)+(z 0+z 1)) *
        (binaryPart (binaryLinear l)-(z 0+z 1)) * binaryPart H := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [c,Fin.cases_zero,Fin.cases_succ,hlin,map_one,one_mul,map_neg,neg_mul,
      ← sub_eq_add_neg,map_zero,zero_mul,add_zero,binaryPart,hv',map_prod,mul_assoc]
  rw [hp,opposite_markers_eval F (binaryLinear l) H marked,jointMarkerForm_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private def twoMarkersIndex : FormIndex 2 :=
  Finsupp.single (.inr 0) 1 + Finsupp.single (.inr 1) 1

private theorem tail_add_twoMarkers (d : FormIndex 2) (h0 : d (.inr 0)=1) (h1 : d (.inr 1)=1) :
    (binaryTail d).mapDomain (Sum.inl : Fin 2 → FormLetter 2) + twoMarkersIndex = d := by
  apply Finsupp.ext
  rintro (j | j)
  · rw [Finsupp.add_apply,Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    simp [binaryTail,twoMarkersIndex]
  · rw [Finsupp.add_apply,Finsupp.mapDomain_of_notMem_range _ _ (by simp),zero_add]
    fin_cases j <;> simp [twoMarkersIndex,h0,h1]

private theorem pairPart_coeff_both (D : Binary) (d : FormIndex 2)
    (h0 : d (.inr 0) ≤ 1) (h1 : d (.inr 1) ≤ 1) :
    (pairPart D).coeff d =
      if d (.inr 0)=1 ∧ d (.inr 1)=1 then D.coeff (binaryTail d) else 0 := by
  by_cases hzero : d (.inr 0)=0
  · simp [hzero,pairPart_coeff_zero]
  have h01 : d (.inr 0)=1 := by omega
  have hd1' : (d-Finsupp.single (Sum.inr 0 : FormLetter 2) (1:ℕ)) (Sum.inr 1) = d (Sum.inr 1) := by
    simp [Finsupp.tsub_apply]
  simp only [pairPart,z,mul_assoc,coeff_X_mul',Finsupp.mem_support_iff,hd1',h01,true_and]
  by_cases hz : d (.inr 1)=0
  · simp [hz]
  have h11 : d (.inr 1)=1 := by omega
  have he : d-Finsupp.single (Sum.inr 0) 1-Finsupp.single (Sum.inr 1) 1 =
      (binaryTail d).mapDomain (Sum.inl : Fin 2 → FormLetter 2) := by
    rw [← tsub_add_eq_tsub_tsub, ← twoMarkersIndex]
    conv_lhs => rw [← tail_add_twoMarkers d h01 h11]
    rw [add_tsub_cancel_right]
  simp [h11,he,binaryPart]
  exact coeff_rename_mapDomain Sum.inl Sum.inl_injective D (binaryTail d)

private theorem unmarked_index_eq_tail (d : FormIndex 2) (h : ∀ j, d (.inr j)=0) :
    (binaryTail d).mapDomain (Sum.inl : Fin 2 → FormLetter 2) = d := by
  apply Finsupp.ext
  rintro (j | j)
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    rfl
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp),h]

/-- A joint-marker form vanishing on all binary arguments has no surviving
coefficient derivative containing both markers. -/
theorem joint_partials_zero_of_jointMarkerForm_zero {b : ℕ}
    (F : Equation 2) (degree : ∀ d ∈ F.vars, d.degree=b)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (joint_zero : ∀ A D : Binary, A.IsHomogeneous b → D.IsHomogeneous (b-2) →
      jointMarkerForm F A D = 0)
    (d : FormIndex 2) (hd : d ∈ F.vars) (h0 : d (.inr 0)=1) (h1 : d (.inr 1)=1) :
    pderiv d F = 0 := by
  let Q := pderiv d F
  have hdm (j : Fin 2) : d (.inr j)=1 := by fin_cases j <;> assumption
  have hQ (j : Fin 2) : Q.IsWeightedHomogeneous (coefficientMarkerWeight j) 0 :=
    (marked j).pderiv (by simp [coefficientMarkerWeight,hdm j])
  have hc (r : FormIndex 2) (hr : r ∈ Q.vars) : ∀ j, r (.inr j)=0 := by
    intro j
    have hh (i : Fin 2) : Q.IsWeightedHomogeneous (coefficientMarkerWeight i) (if i ∈ (∅ : Finset (Fin 2)) then 1 else 0) := by simp [hQ i]
    exact lower_marker_support_subset Q ∅ hh hr (by simp)
  have htail : (binaryTail d).degree = b-2 := by
    have hh := congrArg Finsupp.degree (tail_add_twoMarkers d h0 h1)
    simp only [map_add,Finsupp.degree_mapDomain,twoMarkersIndex,Finsupp.degree_single,degree d hd] at hh
    omega
  apply MvPolynomial.funext
  intro y
  let A : Binary := ∑ r ∈ Q.vars, monomial (binaryTail r) (y r)
  let D : Binary := monomial (binaryTail d) 1
  have hA : A.IsHomogeneous b := by
    apply IsHomogeneous.sum
    intro r hr
    apply isHomogeneous_monomial
    have he := congrArg Finsupp.degree (unmarked_index_eq_tail r (hc r hr))
    rw [Finsupp.degree_mapDomain,degree r (vars_pderiv_subset F d hr)] at he
    exact he
  have hD : D.IsHomogeneous (b-2) := isHomogeneous_monomial _ htail
  have hh := joint_zero A D hA hD
  rw [jointMarkerForm,Finset.sum_eq_single_of_mem d hd] at hh
  · have hr := pairPart_coeff_both D d (by omega) (by omega)
    rw [h0,h1] at hr
    simp [D] at hr
    change (pairPart D).coeff d * eval (fun u => (binaryPart A).coeff u) Q = 0 at hh
    rw [hr,one_mul] at hh
    rw [map_zero, ← hh]
    apply eval_eq_of_agree_vars
    intro r hr
    have hrcoeff : (binaryPart A).coeff r = A.coeff (binaryTail r) := by
      unfold binaryPart
      nth_rw 1 [← unmarked_index_eq_tail r (hc r hr)]
      rw [coeff_rename_mapDomain _ Sum.inl_injective]
    rw [hrcoeff]
    change y r = (∑ v ∈ Q.vars, monomial (binaryTail v) (y v) : Binary).coeff (binaryTail r)
    rw [coeff_sum,Finset.sum_eq_single_of_mem r hr]
    · simp
    · intro v hv hne
      have hn : binaryTail v ≠ binaryTail r := by
        intro he
        apply hne
        rw [← unmarked_index_eq_tail v (hc v hv), ← unmarked_index_eq_tail r (hc r hr),he]
      simp [coeff_monomial,hn]
  · intro r hr hne
    rw [pairPart_coeff_both D r (exponent_squarefree_at F (marked 0) r hr)
      (exponent_squarefree_at F (marked 1) r hr)]
    split_ifs with h
    · have hn : binaryTail d ≠ binaryTail r := by
        intro he
        apply hne
        rw [← tail_add_twoMarkers d h0 h1, ← tail_add_twoMarkers r h.1 h.2,he]
      simp [D,coeff_monomial,hn]
    · simp

private theorem pderiv_ne_zero_of_mem_vars {σ : Type*} (F : MvPolynomial σ ℂ) (d : σ)
    (hd : d ∈ F.vars) : pderiv d F ≠ 0 := by
  obtain ⟨m,hm,hmd⟩ := (mem_vars_iff_mem_support d).mp hd
  intro hz
  have hp := congrArg (fun P : MvPolynomial σ ℂ => P.coeff (m-Finsupp.single d 1)) hz
  have hn := Finsupp.mem_support_iff.mp hmd
  rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel hn,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hp
  have hv : (m-Finsupp.single d (1:ℕ)) d + 1 = m d := by
    simp only [Finsupp.tsub_apply,Finsupp.single_eq_same]
    omega
  have hv' : ((m-Finsupp.single d (1:ℕ)) d : ℂ)+1 = (m d : ℂ) := by exact_mod_cast hv
  rw [hv'] at hp
  exact (mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_ne_zero.mpr hn)) hp

/-- The binary Wronskian input for the actual joint-marker form. -/
def JointMarkerWronskianInjective : Prop :=
  ∀ {a b : ℕ}, a+2 ≤ b → ∀ F : Equation 2, F.IsHomogeneous a →
    (∀ d ∈ F.vars, d.degree = b) →
    (∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1) →
    (∀ l : Fin 2 → ℂ, ∀ H : Binary, H.IsHomogeneous (b-2) →
      jointMarkerForm F (binaryLinear l^2 * H) H = 0) →
    ∀ A D : Binary, A.IsHomogeneous b → D.IsHomogeneous (b-2) → jointMarkerForm F A D = 0

/-- The Wronskian injection reduces the two-marker base case to equations
whose coefficient variables contain at most one of the two markers. -/
theorem pair_marker_separated_of_wronskian (injective : JointMarkerWronskianInjective)
    {a b : ℕ} (hab : a+2 ≤ b) (F : Equation 2) (hom : F.IsHomogeneous a)
    (degree : ∀ d ∈ F.vars, d.degree = b)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (split : aeval (formalCoefficients b 2) F = 0) :
    ∀ d ∈ F.vars, d (.inr 0)=0 ∨ d (.inr 1)=0 := by
  by_cases hb : 2 < b
  · have h := injective hab F hom degree marked
      (jointMarkerForm_repeated_factor_zero hb F marked split)
    intro d hd
    by_contra! hh
    have h0 : d (.inr 0)=1 := by have he := exponent_squarefree_at F (marked 0) d hd; omega
    have h1 : d (.inr 1)=1 := by have he := exponent_squarefree_at F (marked 1) d hd; omega
    exact pderiv_ne_zero_of_mem_vars F d hd (joint_partials_zero_of_jointMarkerForm_zero F degree marked h d hd h0 h1)
  · have ha : a=0 := by omega
    rw [constant_equation_zero F (ha ▸ hom) split]
    simp

end
end Foulkes.MarkedBinary
