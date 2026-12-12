import Foulkes.FixedScale.ShiftSparse.Geometry
import Foulkes.FixedScale.Uncapped.Strip
import Foulkes.FixedScale.Uncapped.Pressure

namespace Foulkes.FixedScale.ShiftSparse

open Finset Real MvPolynomial Foulkes.Finite Parts Uncapped
open scoped Classical

noncomputable section

def shellCoefficient {t : ℕ} (B : ℕ) (σ : Fin t → ℕ) : ℝ :=
  ((E t B * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted σ)) : ℝ)

theorem card_horizontalPredecessors_le {t : ℕ} {μ : Fin (t+1) → ℕ} (hμ : Antitone μ) (k : ℕ) :
    (horizontalPredecessors μ k).card ≤ (μ 0+1)^(t+1) := by
  have h : horizontalPredecessors μ k ⊆ Fintype.piFinset (fun _ : Fin (t+1) => range (μ 0+1)) := by
    intro σ hσ
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le (((mem_horizontalPredecessors _ _ _).mp hσ).below i |>.trans
      (hμ (Fin.zero_le i))))
  exact (card_le_card h).trans_eq (by simp)

/-- A maximizing predecessor is chosen before any spatial contour is fixed. -/
theorem exists_max_shell {r : ℕ} (x : Configuration r) (hx : x.Legal) (j : ℕ)
    (hj : x.a ≤ j) (hm : j < x.second) :
    ∃ σ : Fin (r+2) → ℕ, Horizontal (fun i ↦ x.rows i.succ) σ (j+1) ∧
      sourceShells x j ≤ ((horizontalPredecessors (fun i ↦ x.rows i.succ) (j+1)).card:ℝ) *
        shellCoefficient x.tailSize σ := by
  let μ : Fin (r+2) → ℕ := fun i ↦ x.rows i.succ
  let S := horizontalPredecessors μ (j+1)
  have hμ : Antitone μ := fun _ _ h ↦ x.sorted (Fin.succ_le_succ_iff.mpr h)
  obtain ⟨σ₀,hσ₀⟩ := horizontal_exists_of_head hμ (Nat.succ_le_of_lt hm)
  obtain ⟨σ,hσ,hmax⟩ := exists_max_image S (shellCoefficient x.tailSize)
    ⟨σ₀,(mem_horizontalPredecessors _ _ _).mpr hσ₀⟩
  refine ⟨σ,(mem_horizontalPredecessors _ _ _).mp hσ,(sourceShells_le_horizontal_sum x hx j hj).trans ?_⟩
  change (∑ ρ ∈ S, shellCoefficient x.tailSize ρ) ≤ _
  exact (sum_le_sum hmax).trans_eq (by simp [S,μ,nsmul_eq_mul])

private theorem E_nonneg {t : ℕ} (B : ℕ) :
    AbsDominated (E t B) (E t B) := by
  rw [E_eq_completePrefix,completePrefix]
  apply AbsDominated.sum
  intro n _
  apply nonneg_completeWeight
  intro a e
  rw [coeff_monomial]
  split <;> norm_num

private def unsignedAlternant (k : ℕ) : P k :=
  ∑ p : Equiv.Perm (Fin k), monomial (stripExponent (fun i ↦ weightStaircase k (p i))) 1

private theorem unsignedAlternant_majorizes (k : ℕ) :
    AbsDominated (stripAlternant (weightStaircase k)) (unsignedAlternant k) := by
  unfold stripAlternant unsignedAlternant
  apply AbsDominated.sum
  intro p _
  apply AbsDominated.monomial
  rcases Int.units_eq_one_or p.sign with h|h <;> simp [h]

private theorem eval_part {k : ℕ} (v : Fin k → ℝ) (m : Fin k →₀ ℕ) :
    (monomial m (1:ℤ)).eval₂ (Int.castRingHom ℝ) (fun i ↦ exp (v i)) = exp (partLog v m) := by
  rw [eval₂_monomial,map_one,one_mul,Finsupp.prod_pow]
  simp_rw [← exp_nat_mul,← exp_sum,partLog]

private theorem eval_unsignedAlternant_le {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i < 0) :
    (unsignedAlternant k).eval₂ (Int.castRingHom ℝ) (fun i ↦ exp (v i)) ≤ k.factorial := by
  unfold unsignedAlternant
  rw [eval₂_sum]
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), (1:ℝ) := by
      refine sum_le_sum fun p _ ↦ ?_
      rw [eval_part]
      exact exp_le_one_iff.mpr (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) (hv i).le)
    _ = _ := by simp [Fintype.card_perm]

private theorem eval_E_le {k B : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i < 0) :
    (E k B).eval₂ (Int.castRingHom ℝ) (fun i ↦ exp (v i)) ≤ ((B:ℝ)+1)*
      exp (∑ m : PartIndex k 2 B, binaryPotential (partLog v m.val)) := by
  have hm (m : PartIndex k 2 B) : partLog v m.val < 0 := by
    have he : 1 ≤ ∑ i, m.val i := by rw [← Finsupp.degree_eq_sum]; omega
    exact Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv i).le) (by
      obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt he)
      exact ⟨i,mem_univ _,mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (hv i)⟩)
  rw [E_eq_completePrefix,completePrefix,eval₂_sum]
  have he (n : ℕ) : (completeWeight (fun m : PartIndex k 2 B ↦ monomial m.val (1:ℤ)) n).eval₂
      (Int.castRingHom ℝ) (fun i ↦ exp (v i)) ≤ exp (∑ m : PartIndex k 2 B, binaryPotential (partLog v m.val)) := by
    change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun i ↦ exp (v i))
      (completeWeight (fun m : PartIndex k 2 B ↦ monomial m.val (1:ℤ)) n) ≤ _
    rw [completeWeight_map]
    simp only [coe_eval₂Hom,eval_part]
    have ht := completeWeight_mul_pow_le_prod (t:=1) (y:=fun m : PartIndex k 2 B ↦ exp (partLog v m.val))
      zero_le_one (fun _ ↦ (exp_pos _).le) (fun m ↦ by simpa only [one_mul] using exp_lt_one_iff.mpr (hm m)) n
    simp only [one_pow,one_mul] at ht
    refine ht.trans_eq ?_
    rw [exp_sum]
    apply prod_congr rfl
    intro m _
    rw [binaryPotential,exp_neg,exp_log (sub_pos.mpr (exp_lt_one_iff.mpr (hm m)))]
  exact (sum_le_sum (fun n _ ↦ he n)).trans_eq (by simp [nsmul_eq_mul])

/-- The individual shell coefficient is bounded by the real Euler product
at the chosen spatial contour, with a polynomial prefactor. -/
theorem shellCoefficient_le {k B : ℕ} (σ : Fin k → ℕ) {v : Fin k → ℝ} (hv : ∀ i, v i < 0) :
    shellCoefficient B σ ≤ ((B:ℝ)+1)*k.factorial *
      exp ((∑ m : PartIndex k 2 B, binaryPotential (partLog v m.val)) -
        ∑ i, v i * youngShifted σ i) := by
  let e := stripExponent (youngShifted σ)
  let V := ∑ i, v i * youngShifted σ i
  let P := ∑ m : PartIndex k 2 B, binaryPotential (partLog v m.val)
  have h := ((E_nonneg B).mul (unsignedAlternant_majorizes k)).coeff_mul_weight_le_eval
    (fun i ↦ (exp_pos (v i)).le) e
  have hW : (∏ i, exp (v i)^e i) = exp V := by
    simp_rw [← exp_nat_mul,← exp_sum,e,stripExponent_apply,V,mul_comm]
  rw [hW, eval₂_mul] at h
  have hE : 0 ≤ (E k B).eval₂ (Int.castRingHom ℝ) (fun i ↦ exp (v i)) := by
    rw [MvPolynomial.eval₂_eq']
    exact sum_nonneg fun a _ ↦ mul_nonneg (by change 0 ≤ (((E k B).coeff a : ℤ):ℝ); exact_mod_cast (E_nonneg (t:=k) B).nonneg a)
      (prod_nonneg (fun _ _ ↦ by positivity))
  have h₁ := h.trans ((mul_le_mul_of_nonneg_left (eval_unsignedAlternant_le hv) hE).trans
    (mul_le_mul_of_nonneg_right (eval_E_le hv) (Nat.cast_nonneg _)))
  change |shellCoefficient B σ| * exp V ≤ (((B:ℝ)+1)*exp P)*k.factorial at h₁
  refine (le_abs_self _).trans (((le_div_iff₀ (exp_pos V)).mpr h₁).trans_eq ?_)
  rw [exp_sub]
  ring

theorem card_partIndex_le {k lo B : ℕ} : Fintype.card (PartIndex k lo B) ≤ (B+1)^k := by
  have hcoord (m : PartIndex k lo B) (i : Fin k) : m.val i ≤ B := by
    apply le_trans _ m.property.2
    rw [Finsupp.degree_eq_sum]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  let g (m : PartIndex k lo B) : Fin k → Fin (B+1) := fun i ↦ ⟨m.val i,
    Nat.lt_succ_of_le (hcoord m i)⟩
  have hg : Function.Injective g := by
    intro m n h
    apply Subtype.ext
    ext i
    exact congrArg (fun f : Fin k → Fin (B+1) ↦ (f i).val) h
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective g hg

/-- Removing oversized parts from the real normalization costs at most
an exponentially suppressed contribution times the number of parts. -/
theorem shell_pressure_le {r a B : ℕ} (h : a ≤ B) {v : Fin (r+2) → ℝ}
    (hv : ∀ i, v i < 0) (head : ∀ i, v i ≤ v 0) (ht : exp ((a:ℝ)*v 0) ≤ 1/2) :
    (∑ m : PartIndex (r+2) 2 B, binaryPotential (partLog v m.val)) ≤
      Spatial.pressure (Spatial.parts (r+2) a 2) 0 v +
        2*((B:ℝ)+1)^(r+2)*exp ((a:ℝ)*v 0) := by
  let f (m : PartIndex (r+2) 2 B) := binaryPotential (partLog v m.val)
  let S := (univ : Finset (PartIndex (r+2) 2 B)).filter (fun m ↦ m.val.degree ≤ a)
  let T := (univ : Finset (PartIndex (r+2) 2 B)).filter (fun m ↦ ¬m.val.degree ≤ a)
  let g (m : PartIndex (r+2) 2 a) : PartIndex (r+2) 2 B := ⟨m.val,m.property.1,m.property.2.trans h⟩
  have hg : Function.Injective g := fun m n he ↦ Subtype.ext (congrArg (fun q : PartIndex (r+2) 2 B ↦ q.val) he)
  have hS : S = univ.image g := by
    ext m
    constructor
    · intro hm
      have ha := (mem_filter.mp hm).2
      exact mem_image.mpr ⟨⟨m.val,m.property.1,ha⟩,mem_univ _,Subtype.ext rfl⟩
    · intro hm
      obtain ⟨m,_,rfl⟩ := mem_image.mp hm
      exact mem_filter.mpr ⟨mem_univ _,m.property.2⟩
  have hS' : ∑ m ∈ S, f m ≤ Spatial.pressure (Spatial.parts (r+2) a 2) 0 v := by
    rw [hS,sum_image hg.injOn]
    simpa only [zero_add,zero_mul,add_zero] using
      nonsingleton_tilt_pressure_le (le_rfl : a ≤ a) hv head (τ:=0) le_rfl (by linarith only [hv 0])
  have hT (m : PartIndex (r+2) 2 B) (hm : m ∈ T) : f m ≤ 2*exp ((a:ℝ)*v 0) := by
    have ha : (a:ℝ) ≤ m.val.degree := by exact_mod_cast (le_of_lt (lt_of_not_ge (mem_filter.mp hm).2))
    have he := exp_le_exp.mpr ((partLog_le_head head m.val).trans (mul_le_mul_of_nonpos_right ha (hv 0).le))
    exact (neg_log_one_sub_le_two_mul (exp_pos _).le (he.trans ht)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  have hT' : (∑ m ∈ T, f m) ≤ 2*((B:ℝ)+1)^(r+2)*exp ((a:ℝ)*v 0) := by
    have hc : (T.card:ℝ) ≤ ((B:ℝ)+1)^(r+2) := by
      exact_mod_cast ((card_le_univ T).trans card_partIndex_le)
    calc
      _ ≤ ∑ _ ∈ T, 2*exp ((a:ℝ)*v 0) := sum_le_sum hT
      _ = (T.card:ℝ)*(2*exp ((a:ℝ)*v 0)) := by simp [nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  change (∑ m, f m) ≤ _
  have he : (∑ m ∈ S, f m)+(∑ m ∈ T, f m) = ∑ m, f m :=
    sum_filter_add_sum_filter_not (s:=univ) _ f
  rw [← he]
  exact add_le_add hS' hT'

end
end Foulkes.FixedScale.ShiftSparse
