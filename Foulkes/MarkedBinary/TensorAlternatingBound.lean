import Foulkes.MarkedBinary.TensorWordBasis

namespace Foulkes.MarkedBinary

open Equiv Module TensorProduct
open scoped BigOperators Classical TensorProduct
noncomputable section

variable {K M ι : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
variable [Invertible (2 : K)]

theorem tensorAdjacentSwap_coord (p : Module.End K M) (b : Basis ι K M) (g : ι → Fin 3)
    (hp : ∀ i, p (b i) = (-1:K)^((g i).val) • b i)
    {n : ℕ} (i : Fin n) (w : Fin (n+1) → ι) (x : tensorPower K M (n+1)) :
    (tensorWordBasis b (n+1)).coord (w ∘ adjacentPerm i) (tensorAdjacentSwap p n i x) =
      (-1:K)^((g (w i.castSucc)).val*(g (w i.succ)).val) * (tensorWordBasis b (n+1)).coord w x := by
  let B := tensorWordBasis b (n+1)
  let c := (-1:K)^((g (w i.castSucc)).val*(g (w i.succ)).val)
  have he : (B.coord (w ∘ adjacentPerm i)).comp (tensorAdjacentSwap p n i) = c • B.coord w := by
    apply B.ext
    intro q
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul]
    change B.coord (w ∘ adjacentPerm i) (tensorAdjacentSwap p n i (tensorWordBasis b (n+1) q)) =
      c * B.coord w (B q)
    rw [tensorAdjacentSwap_wordBasis p b g hp, map_smul]
    by_cases h : q = w
    · subst q
      simp [B,Basis.coord,c,smul_eq_mul]
    · have h' : q ∘ adjacentPerm i ≠ w ∘ adjacentPerm i := by
        intro he
        apply h
        funext j
        have he' := congrFun he (adjacentPerm i j)
        simpa only [Function.comp_apply, adjacentPerm_involutive i j] using he'
      simp [B,Basis.coord,h,h',smul_eq_mul]
  exact DFunLike.congr_fun he x

private theorem coord_nonzero_permute (p : Module.End K M) (b : Basis ι K M) (g : ι → Fin 3)
    (hp : ∀ i, p (b i) = (-1:K)^((g i).val) • b i)
    {n : ℕ} {x : tensorPower K M (n+1)} (hx : x ∈ gradedAlternatingTensors p n)
    (σ : Equiv.Perm (Fin (n+1))) (w : Fin (n+1) → ι)
    (hw : (tensorWordBasis b (n+1)).coord w x ≠ 0) :
    (tensorWordBasis b (n+1)).coord (w ∘ σ) x ≠ 0 := by
  let B := tensorWordBasis b (n+1)
  let S : Set (Equiv.Perm (Fin (n+1))) := Set.range adjacentPerm
  have hσ : σ ∈ Submonoid.closure S := by
    rw [show Submonoid.closure S = ⊤ from Equiv.Perm.mclosure_swap_castSucc_succ n]
    trivial
  refine Submonoid.closure_induction
    (motive:=fun (τ : Equiv.Perm (Fin (n+1))) _ => ∀ v, B.coord v x ≠ 0 → B.coord (v ∘ τ) x ≠ 0)
    ?_ ?_ ?_ hσ w hw
  · rintro _ ⟨i,rfl⟩ v hv hzero
    have he := tensorAdjacentSwap_coord p b g hp i v x
    change B.coord (v ∘ adjacentPerm i) (tensorAdjacentSwap p n i x) = _ at he
    rw [hx i,map_neg,hzero,neg_zero] at he
    exact hv ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  · intro v hv
    exact hv
  · intro σ τ _ _ hσ hτ v hv
    exact hτ (v ∘ σ) (hσ v hv)

omit [Invertible (2 : K)] [CharZero K] in
private theorem word_degree_exists_pair {n : ℕ} (g : Fin n → Fin 3)
    (hg : n+1 < ∑ i, (g i).val) :
    ∃ i j : Fin n, i ≠ j ∧ (g i).val = 2 ∧ (g j).val = 2 := by
  by_contra h
  push Not at h
  by_cases he : ∃ i, (g i).val = 2
  · obtain ⟨i,hi⟩ := he
    have hle : ∀ j ∈ Finset.univ.erase i, (g j).val ≤ 1 := by
      intro j hj
      have hn := h i j ((Finset.mem_erase.mp hj).1.symm) hi
      have hjlt := (g j).isLt
      omega
    have hb :
        (∑ j ∈ Finset.univ.erase i, (g j).val) ≤ ∑ j ∈ Finset.univ.erase i, 1 :=
      Finset.sum_le_sum hle
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hi] at hg
    simp at hb
    have hn := i.isLt
    omega
  · simp only [not_exists] at he
    have hb : (∑ j, (g j).val) ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum (fun j _ => by
      have hne := he j
      have hjlt := (g j).isLt
      omega)
    simp at hb
    omega

private theorem coord_zero_of_repeated_degreeTwo (p : Module.End K M) (b : Basis ι K M)
    (g : ι → Fin 3) (hp : ∀ i, p (b i) = (-1:K)^((g i).val) • b i)
    {n : ℕ} {x : tensorPower K M (n+1)} (hx : x ∈ gradedAlternatingTensors p n)
    (w : Fin (n+1) → ι) (i j : Fin (n+1)) (hij : i ≠ j)
    (hEq : w i = w j) (hg : (g (w i)).val = 2) :
    (tensorWordBasis b (n+1)).coord w x = 0 := by
  cases n with
  | zero => exact False.elim (hij (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)))
  | succ n =>
    let a : Fin (n+2) := 0
    let c : Fin (n+2) := (0 : Fin (n+1)).succ
    let σ₁ := Equiv.swap a i
    let k := σ₁ j
    have hka : k ≠ a := fun h => hij (σ₁.injective (by simpa [σ₁,k] using h.symm))
    let σ₂ := Equiv.swap c k
    let σ := σ₁ * σ₂
    have hσa : σ a = i := by
      change σ₁ (Equiv.swap c k a) = i
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [a,c]) hka.symm]
      simp [σ₁]
    have hσc : σ c = j := by
      change σ₁ (Equiv.swap c k c) = j
      rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_self _ _ _
    let v := w ∘ σ
    have hvc : v a = v c := by
      change w (σ a) = w (σ c)
      rw [hσa,hσc,hEq]
    have hs : v ∘ adjacentPerm (0 : Fin (n+1)) = v := by
      funext u
      change v (Equiv.swap a c u) = v u
      by_cases h' : u = a
      · subst u; simpa using hvc.symm
      by_cases h'' : u = c
      · subst u; simpa using hvc
      rw [Equiv.swap_apply_of_ne_of_ne h' h'']
    have he := tensorAdjacentSwap_coord p b g hp (0 : Fin (n+1)) v x
    rw [hs,hx _,map_neg] at he
    have hga : (g (v a)).val = 2 := by
      change (g (w (σ a))).val = 2
      rwa [hσa]
    have hgc : (g (v c)).val = 2 := by rw [← hvc,hga]
    change -(tensorWordBasis b (n+2)).coord v x =
      (-1:K)^((g (v a)).val*(g (v c)).val)*(tensorWordBasis b (n+2)).coord v x at he
    rw [hga,hgc] at he
    norm_num at he
    have hv : (tensorWordBasis b (n+2)).coord v x = 0 := by
      have hh : (2:K)*(tensorWordBasis b (n+2)).coord v x = 0 := by
        change (2:K)*((tensorWordBasis b (n+2)).repr x) v = 0
        linear_combination -he
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    by_contra hw
    exact (coord_nonzero_permute p b g hp hx σ w hw) hv

omit [Invertible (2 : K)] [CharZero K] in
private theorem tensorWordDegree_coord_zero (b : Basis ι K M) (g : ι → Fin 3)
    {n k : ℕ} {x : tensorPower K M n} (hx : x ∈ tensorWordDegree b g n k)
    (w : Fin n → ι) (hw : (∑ i, (g (w i)).val) ≠ k) :
    (tensorWordBasis b n).coord w x = 0 := by
  have hle : tensorWordDegree b g n k ≤ LinearMap.ker ((tensorWordBasis b n).coord w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hv : v.val ≠ w := fun h => hw (h ▸ v.property)
    simp [Basis.coord,hv]
  exact LinearMap.mem_ker.mp (hle hx)

/-- If degree two is one-dimensional, an alternating tensor in p slots has
homological degree at most p+1. -/
theorem tensorWordDegree_alternating_eq_zero (p : Module.End K M) (b : Basis ι K M)
    (g : ι → Fin 3) (hp : ∀ i, p (b i) = (-1:K)^((g i).val) • b i)
    (htop : ∀ i j, (g i).val = 2 → (g j).val = 2 → i=j)
    {n k : ℕ} (hk : n+2 < k) {x : tensorPower K M (n+1)}
    (ha : x ∈ gradedAlternatingTensors p n) (hg : x ∈ tensorWordDegree b g (n+1) k) :
    x = 0 := by
  apply (tensorWordBasis b (n+1)).repr.injective
  ext w
  change (tensorWordBasis b (n+1)).coord w x = _
  rw [map_zero]
  by_cases hw : (∑ i, (g (w i)).val) = k
  · have hlt : (n+1)+1 < ∑ i, (g (w i)).val := by omega
    obtain ⟨i,j,hij,hi,hj⟩ := word_degree_exists_pair (g ∘ w) hlt
    exact coord_zero_of_repeated_degreeTwo p b g hp ha w i j hij (htop _ _ hi hj) hi
  · exact tensorWordDegree_coord_zero b g hg w hw

end
end Foulkes.MarkedBinary
