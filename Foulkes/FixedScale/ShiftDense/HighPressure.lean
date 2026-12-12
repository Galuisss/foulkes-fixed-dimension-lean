import Foulkes.Parts.SourceEvaluation
import Foulkes.FixedScale.Uncapped.Pressure
import Foulkes.FixedScale.FarSource

namespace Foulkes.FixedScale.ShiftDense

open Finset Foulkes.Finite Spatial Parts TailStability Real
open scoped Classical
noncomputable section

variable {k a B : ℕ} {u : ℝ} {v : Fin k → ℝ}

private def degree (β : FirstRowAlphabet k B) : ℕ := β.1.val
private def exponents (β : FirstRowAlphabet k B) : Fin k → ℕ := β.2.val
private def shellLog (u : ℝ) (v : Fin k → ℝ) (β : FirstRowAlphabet k B) : ℝ :=
  u+∑ i, (exponents β i:ℝ)*v i

private theorem degree_eq_sum (β : FirstRowAlphabet k B) : ∑ i, exponents β i = degree β :=
  (mem_piAntidiag.mp β.2.property).1

private theorem exponents_injective : Function.Injective (@exponents k B) := by
  rintro ⟨i,α⟩ ⟨j,β⟩ h
  have hs := congrArg (fun m : Fin k → ℕ => ∑ l,m l) h
  change (∑ l, α.val l) = ∑ l, β.val l at hs
  rw [(mem_piAntidiag.mp α.property).1,(mem_piAntidiag.mp β.property).1] at hs
  have hi : i = j := Fin.ext hs
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext h)

private theorem exponents_le (β : FirstRowAlphabet k B) (i : Fin k) : exponents β i ≤ degree β := by
  rw [← degree_eq_sum]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

private theorem shellLog_le (hv : ∀ i,v i ≤ 0) (β : FirstRowAlphabet k B) :
    shellLog u v β ≤ u :=
  add_le_of_nonpos_right (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv i))

private theorem shellLog_exp (β : FirstRowAlphabet k B) :
    exp (shellLog u v β) = exp u*innerRealWeight (fun i => exp (v i)) β.2 := by
  unfold shellLog innerRealWeight
  simp only [exp_add,exp_sum,exp_nat_mul,exponents]

private theorem card_degree_le (C : ℕ) (L : Finset (FirstRowAlphabet k B))
    (hL : ∀ β ∈ L, degree β ≤ C) : L.card ≤ (C+1)^k := by
  let e (β : L) (i : Fin k) : Fin (C+1) :=
    ⟨exponents β.val i,Nat.lt_succ_of_le ((exponents_le β.val i).trans (hL β.val β.property))⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply exponents_injective
    exact funext (fun i => congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective e he

private def coreAtom (β : FirstRowAlphabet k B) (hβ : degree β ≤ a) : Spatial.Atom k a :=
  ⟨Fin.cons (a-degree β) (exponents β),mem_piAntidiag.mpr ⟨by
    rw [Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [degree_eq_sum,Nat.sub_add_cancel hβ],by simp⟩⟩

private theorem coreAtom_part (β : FirstRowAlphabet k B) (hβ : degree β ≤ a) :
    part (coreAtom β hβ) = exponents β := rfl

private theorem binaryPotential_nonneg_local {s : ℝ} (h : s < 0) : 0 ≤ binaryPotential s := by
  unfold binaryPotential
  exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr ((exp_lt_one_iff.mpr h).le))
    (sub_le_self _ (exp_pos _).le))

private theorem binaryPotential_mono_local {s t : ℝ} (h : s ≤ t) (ht : t < 0) :
    binaryPotential s ≤ binaryPotential t := by
  unfold binaryPotential
  exact neg_le_neg (log_le_log (sub_pos.mpr (exp_lt_one_iff.mpr ht))
    (sub_le_sub_left (exp_le_exp.mpr h) 1))

private theorem core_pressure_le (hu : u < 0) (hv : ∀ i, v i ≤ 0) :
    (∑ β ∈ (univ : Finset (FirstRowAlphabet k B)).filter (fun β => 2 ≤ degree β ∧ degree β ≤ a),
       binaryPotential (shellLog u v β)) ≤ pressure (parts k a 2) u v := by
  let S := (univ : Finset (FirstRowAlphabet k B)).filter (fun β => 2 ≤ degree β ∧ degree β ≤ a)
  let f (β : S) := coreAtom β.val (mem_filter.mp β.property).2.2
  have hf : Function.Injective f := by
    intro β γ h
    apply Subtype.ext
    apply exponents_injective
    exact congrArg part h
  have hS : univ.image f ⊆ parts k a 2 := by
    intro α ha
    obtain ⟨β,_,rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change 2 ≤ ∑ i, exponents β.val i
    rw [degree_eq_sum]
    exact (mem_filter.mp β.property).2.1
  let p (α : Spatial.Atom k a) := binaryPotential (logAt α u v)
  have hh := sum_le_sum_of_subset_of_nonneg (f:=p) hS (fun α _ _ =>
    binaryPotential_nonneg_local (add_neg_of_neg_of_nonpos hu
      (sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv j))))
  rw [sum_image hf.injOn] at hh
  have he (β : S) : p (f β) = binaryPotential (shellLog u v β.val) := rfl
  simp only [he] at hh
  exact (sum_coe_sort (s:=S) (f:=fun β => binaryPotential (shellLog u v β))).symm.trans_le hh

theorem shell_weight_lt (hu : u < 0) (hv : ∀ i, v i ≤ 0) (β : FirstRowAlphabet k B) :
    exp u*innerRealWeight (fun i => exp (v i)) β.2 < 1 := by
  rw [← shellLog_exp]
  exact exp_lt_one_iff.mpr ((shellLog_le hv β).trans_lt hu)

/-- The empty and singleton terms cost a fixed multiple of the pole
pressure. Terms above the finite cutoff are bounded using the head radius. -/
theorem shell_euler_le_pressure (head : Fin k) (ha : 2 ≤ a) (hu : u < 0) (hv : ∀ i,v i < 0)
    (hhead : ∀ i, v i ≤ v head) (ht : exp ((a:ℝ)*v head) ≤ 1/2) :
    (∏ β : FirstRowAlphabet k B, (1-exp u*innerRealWeight (fun i => exp (v i)) β.2)⁻¹) ≤
      exp (pressure (parts k a 2) u v + (2:ℝ)^k*binaryPotential u +
        2*((B:ℝ)+1)^k*exp ((a:ℝ)*v head)) := by
  let p (β : FirstRowAlphabet k B) := binaryPotential (shellLog u v β)
  let L := (univ : Finset (FirstRowAlphabet k B)).filter (fun β => degree β < 2)
  let S := (univ : Finset (FirstRowAlphabet k B)).filter (fun β => 2 ≤ degree β ∧ degree β ≤ a)
  let T := (univ : Finset (FirstRowAlphabet k B)).filter (fun β => a < degree β)
  have hprod : (∏ β : FirstRowAlphabet k B,
      (1-exp u*innerRealWeight (fun i => exp (v i)) β.2)⁻¹) = exp (∑ β,p β) := by
    rw [exp_sum]
    apply prod_congr rfl
    intro β _
    change _ = exp (binaryPotential (shellLog u v β))
    rw [← shellLog_exp (u:=u) (v:=v),binaryPotential,exp_neg,
      exp_log (sub_pos.mpr (exp_lt_one_iff.mpr ((shellLog_le (fun i => (hv i).le) β).trans_lt hu)))]
  have hs : ∑ β,p β = (∑ β ∈ S,p β)+(∑ β ∈ L,p β)+(∑ β ∈ T,p β) := by
    unfold S L T
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro β _
    split_ifs <;> simp_all <;> omega
  have hL : (∑ β ∈ L,p β) ≤ (2:ℝ)^k*binaryPotential u := by
    have hc : (L.card:ℝ) ≤ (2:ℝ)^k := by
      exact_mod_cast card_degree_le 1 L (fun β hβ => Nat.le_of_lt_succ (mem_filter.mp hβ).2)
    have hh := sum_le_sum (s:=L) (fun β _ =>
      binaryPotential_mono_local (shellLog_le (fun i => (hv i).le) β) hu)
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hc (binaryPotential_nonneg_local hu))
  have hT : (∑ β ∈ T,p β) ≤ 2*((B:ℝ)+1)^k*exp ((a:ℝ)*v head) := by
    have hc : (T.card:ℝ) ≤ ((B:ℝ)+1)^k := by
      exact_mod_cast card_degree_le B T (fun β _ => Nat.le_of_lt_succ β.1.isLt)
    have ht' (β) (hβ : β ∈ T) : p β ≤ 2*exp ((a:ℝ)*v head) := by
      have hd : (a:ℝ) ≤ degree β := by exact_mod_cast (mem_filter.mp hβ).2.le
      have h := sum_le_sum (s:=univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (hhead i) (Nat.cast_nonneg (α:=ℝ) (exponents β i)))
      rw [← sum_mul,← Nat.cast_sum,degree_eq_sum] at h
      have hlog := exp_le_exp.mpr ((add_le_of_nonpos_left hu.le).trans
        (h.trans (mul_le_mul_of_nonpos_right hd (hv head).le)) : shellLog u v β ≤ _)
      exact (neg_log_one_sub_le_two_mul (exp_pos _).le (hlog.trans ht)).trans
        (mul_le_mul_of_nonneg_left hlog (by norm_num))
    have hh := sum_le_sum (s:=T) ht'
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring))
  rw [hprod,hs]
  exact exp_le_exp.mpr (add_le_add
    (add_le_add (core_pressure_le hu (fun i => (hv i).le)) hL) hT)

end
end Foulkes.FixedScale.ShiftDense
