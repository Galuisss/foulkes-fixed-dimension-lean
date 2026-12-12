import Foulkes.MarkedBinary.TensorGradeOperator

namespace Foulkes.MarkedBinary

open TensorProduct Module
open scoped TensorProduct
noncomputable section

variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
variable [Invertible (2 : K)]

/-- Homological degree k in the alternating tensor complex. -/
def tensorChainDegree (p G : Module.End K M) (n k : ℕ) : Submodule K (tensorPower K M (n+1)) :=
  gradedAlternatingTensors p n ⊓
    LinearMap.ker (tensorPowerEvenSum G (n+1)-(k:K) • (LinearMap.id : Module.End K _))

omit [CharZero K] in
theorem mem_tensorChainDegree (p G : Module.End K M) (n k : ℕ) (x : tensorPower K M (n+1)) :
    x ∈ tensorChainDegree p G n k ↔ x ∈ gradedAlternatingTensors p n ∧
      tensorPowerEvenSum G (n+1) x = (k:K) • x := by
  simp [tensorChainDegree,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]

omit [Invertible (2 : K)] [CharZero K] in
private theorem eigen_shift {G D : Module.End K M} {c k : K}
    (hD : G*D-D*G = c • D) {x : M} (hx : G x = k • x) :
    G (D x) = (k+c) • (D x) := by
  have hh := DFunLike.congr_fun hD x
  change G (D x)-D (G x)=c • D x at hh
  rw [hx,map_smul] at hh
  rw [add_smul,← hh]
  abel

omit [CharZero K] in
theorem tensorOddSum_mem_tensorChainDegree (p G D : Module.End K M)
    (hp : ∀ x, p (p x) = x) (hd : ∀ x, D (p x) = -p (D x))
    (hG : Commute G p) (hD : G*D-D*G = (-1:K) • D) (n k : ℕ)
    {x : tensorPower K M (n+1)} (hx : x ∈ tensorChainDegree p G n (k+1)) :
    tensorPowerOddSum p D (n+1) x ∈ tensorChainDegree p G n k := by
  rw [mem_tensorChainDegree] at hx ⊢
  refine ⟨?_,?_⟩
  · intro i
    have he := DFunLike.congr_fun (tensorAdjacentSwap_tensorOddSum p D hp hd n i) x
    change tensorAdjacentSwap p n i (tensorPowerOddSum p D (n+1) x) =
      tensorPowerOddSum p D (n+1) (tensorAdjacentSwap p n i x) at he
    rw [he,hx.1 i,map_neg]
  · have he := eigen_shift (tensorPowerOddSum_degree_shift p G D (-1) hG hD (n+1)) hx.2
    simpa using he

omit [Invertible (2 : K)] [CharZero K] in
theorem tensorPowerMap_comp_tensorPowerEvenSum_zero (P E : Module.End K M) (hP : P*E=0) (n : ℕ) :
    tensorPowerMap P n * tensorPowerEvenSum E n = 0 := by
  induction n with
  | zero => simp [tensorPowerEvenSum]
  | succ n ih =>
    change (TensorProduct.map P (tensorPowerMap P n)) *
      (TensorProduct.map E LinearMap.id + TensorProduct.map LinearMap.id (tensorPowerEvenSum E n)) = 0
    apply TensorProduct.ext'
    intro x y
    have h₁ := DFunLike.congr_fun hP x
    have h₂ := DFunLike.congr_fun ih y
    simp only [Module.End.mul_apply,LinearMap.zero_apply] at h₁ h₂
    simp [Module.End.mul_apply,h₁,h₂]

theorem tensorChainDegree_pos_projection_zero (p E P : Module.End K M) (hP : P*E=0)
    (n k : ℕ) (hk : 0 < k)
    {x : tensorPower K M (n+1)} (hx : x ∈ tensorChainDegree p E n k) :
    tensorPowerMap P (n+1) x = 0 := by
  have he := (mem_tensorChainDegree p E n k x).mp hx |>.2
  have h := DFunLike.congr_fun (tensorPowerMap_comp_tensorPowerEvenSum_zero P E hP (n+1)) x
  simp only [Module.End.mul_apply,LinearMap.zero_apply] at h
  rw [he,map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hk.ne')

omit [Invertible (2 : K)] [CharZero K] in
private theorem commute_anticommutator_of_shifts {G D H : Module.End K M}
    (hD : G*D-D*G = -D) (hH : G*H-H*G = H) :
    Commute G (D*H+H*D) := by
  have hD' : G*D = D*G-D := by
    rw [sub_eq_add_neg,add_comm]
    exact sub_eq_iff_eq_add.mp hD
  have hH' : G*H = H*G+H := (sub_eq_iff_eq_add.mp hH).trans (add_comm _ _)
  show G*(D*H+H*D)=(D*H+H*D)*G
  rw [mul_add,← mul_assoc G D,← mul_assoc G H,hD',hH']
  simp only [sub_mul,add_mul,mul_assoc]
  rw [hH',hD',mul_add,mul_sub]
  abel

omit [CharZero K] [Invertible (2 : K)] in

theorem tensorPowerContraction_degree_shift
    (p E d h P : Module.End K M) (hp : ∀ x, p (p x) = x)
    (hd : ∀ x, d (p x) = -p (d x)) (hh : ∀ x, h (p x) = -p (h x))
    (hc : d.comp h + h.comp d = LinearMap.id-P) (hE : Commute E p)
    (hEd : E*d-d*E = -d) (hEh : E*h-h*E = h) (n : ℕ) :
    let G := tensorPowerEvenSum E n
    let U := tensorPowerContraction p h P n
    G*U-U*G = U := by
  let D := tensorPowerOddSum p d n
  let H := tensorPowerOddSum p h n
  let G := tensorPowerEvenSum E n
  let N := tensorPowerEvenSum (LinearMap.id-P) n
  let Q := Polynomial.aeval N (reciprocalPolynomial K n)
  have hD : G*D-D*G = -D := by
    simpa [D,G] using tensorPowerOddSum_degree_shift p E d (-1) hE (by simpa using hEd) n
  have hH : G*H-H*G = H := by
    simpa [H,G] using tensorPowerOddSum_degree_shift p E h 1 hE (by simpa using hEh) n
  have hN : D*H+H*D = N := by
    change (tensorPowerOddSum p d n).comp (tensorPowerOddSum p h n) +
      (tensorPowerOddSum p h n).comp (tensorPowerOddSum p d n) = _
    rw [tensorPowerOddSum_anticommutator _ _ _ hp hd hh,hc]
  have hQ : Commute G Q := commute_aeval_end (hN ▸ commute_anticommutator_of_shifts hD hH) _
  change G*(H*Q)-(H*Q)*G = H*Q
  rw [mul_assoc H Q G,← hQ.eq,← mul_assoc H G Q,← mul_assoc G H Q,← sub_mul,hH]

/-- The alternating tensor contraction lifts a closed tensor to the
next homological degree. -/
theorem tensorChainDegree_lift
    (p E d h P : Module.End K M) (hp : ∀ x, p (p x) = x)
    (hd : ∀ x, d (p x) = -p (d x)) (hh : ∀ x, h (p x) = -p (h x))
    (hd₂ : ∀ x, d (d x) = 0) (hP : ∀ x, P (P x) = P x)
    (hc : d.comp h + h.comp d = LinearMap.id-P) (hE : Commute E p)
    (hEd : E*d-d*E = -d) (hEh : E*h-h*E = h) (n k : ℕ)
    (x : tensorPower K M (n+1)) (hx : x ∈ tensorChainDegree p E n k)
    (hclosed : tensorPowerOddSum p d (n+1) x = 0)
    (hzero : tensorPowerMap P (n+1) x = 0) :
    ∃ y ∈ tensorChainDegree p E n (k+1), tensorPowerOddSum p d (n+1) y = x := by
  have ⟨hH,hS⟩ := tensorPower_contraction p d h P hp hd hh hd₂ hP hc n
  let U := tensorPowerContraction p h P (n+1)
  refine ⟨U x,(mem_tensorChainDegree p E n (k+1) (U x)).mpr ⟨?_,?_⟩,?_⟩
  · intro i
    have he := DFunLike.congr_fun (hS i).eq x
    change tensorAdjacentSwap p n i (U x) = U (tensorAdjacentSwap p n i x) at he
    rw [he,((mem_tensorChainDegree p E n k x).mp hx).1 i,map_neg]
  · have eu := tensorPowerContraction_degree_shift p E d h P hp hd hh hc hE hEd hEh (n+1)
    have hu : tensorPowerEvenSum E (n+1) * U - U * tensorPowerEvenSum E (n+1) = (1:K) • U := by
      simpa [U] using eu
    have he := eigen_shift hu ((mem_tensorChainDegree p E n k x).mp hx).2
    simpa using he
  · have he := DFunLike.congr_fun hH x
    simpa [U,Module.End.mul_apply,hclosed,hzero] using he

end
end Foulkes.MarkedBinary
