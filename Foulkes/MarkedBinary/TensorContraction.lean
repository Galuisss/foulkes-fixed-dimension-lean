import Foulkes.MarkedBinary.TensorPowers
import Mathlib.LinearAlgebra.Lagrange

namespace Foulkes.MarkedBinary

open TensorProduct Polynomial
open scoped TensorProduct
noncomputable section

variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

def tensorPowerMap (P : Module.End K M) : ∀ n, Module.End K (tensorPower K M n)
  | 0 => LinearMap.id
  | n+1 => TensorProduct.map P (tensorPowerMap P n)

def tensorPowerEvenSum (N : Module.End K M) : ∀ n, Module.End K (tensorPower K M n)
  | 0 => 0
  | n+1 => TensorProduct.map N LinearMap.id + TensorProduct.map LinearMap.id (tensorPowerEvenSum N n)

omit [CharZero K] in
theorem tensorPowerOddSum_anticommutator (p f h : Module.End K M)
    (hp : ∀ x, p (p x) = x)
    (hf : ∀ x, f (p x) = -p (f x)) (hh : ∀ x, h (p x) = -p (h x)) (n : ℕ) :
    (tensorPowerOddSum p f n).comp (tensorPowerOddSum p h n) +
        (tensorPowerOddSum p h n).comp (tensorPowerOddSum p f n) =
      tensorPowerEvenSum (f.comp h + h.comp f) n := by
  induction n with
  | zero => simp [tensorPowerOddSum,tensorPowerEvenSum]
  | succ n ih =>
    change (tensorOddSum p f (tensorPowerOddSum p f n)).comp
          (tensorOddSum p h (tensorPowerOddSum p h n)) +
        (tensorOddSum p h (tensorPowerOddSum p h n)).comp
          (tensorOddSum p f (tensorPowerOddSum p f n)) =
      TensorProduct.map (f.comp h + h.comp f) LinearMap.id +
        TensorProduct.map LinearMap.id (tensorPowerEvenSum (f.comp h + h.comp f) n)
    rw [tensorOddSum_anticommutator _ _ _ _ _ hp hf hh,ih]

private def SplitTensor (P : Module.End K M) : ∀ n, tensorPower K M n → Prop
  | 0, _ => True
  | n+1, z => ∃ (x : M) (y : tensorPower K M n), (P x = 0 ∨ P x = x) ∧
      SplitTensor P n y ∧ x ⊗ₜ[K] y = z

omit [CharZero K] in
private theorem span_splitTensor (P : Module.End K M) (hP : ∀ x, P (P x) = P x) (n : ℕ) :
    Submodule.span K {z | SplitTensor P n z} = ⊤ := by
  induction n with
  | zero =>
    apply top_unique
    intro x _
    exact Submodule.subset_span trivial
  | succ n ih =>
    apply top_unique
    intro z htop
    clear htop
    change z ∈ Submodule.span K {z : M ⊗[K] tensorPower K M n | SplitTensor P (n+1) z}
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => exact Submodule.add_mem _ hz hw
    | tmul x y =>
      have h (x : M) (hx : P x = 0 ∨ P x = x) :
          x ⊗ₜ[K] y ∈ Submodule.span K {z | SplitTensor P (n+1) z} := by
        have hy : y ∈ Submodule.span K {z | SplitTensor P n z} := by rw [ih]; trivial
        refine Submodule.span_induction (p:=fun y _ => x ⊗ₜ[K] y ∈
          Submodule.span K {z | SplitTensor P (n+1) z}) ?_ ?_ ?_ ?_ hy
        · intro z hz
          exact Submodule.subset_span ⟨x,z,hx,hz,rfl⟩
        · simpa only [TensorProduct.tmul_zero] using Submodule.zero_mem (Submodule.span K {z | SplitTensor P (n+1) z})
        · intro y z _ _ hy hz
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem _ hy hz
        · intro c y _ hy
          rw [TensorProduct.tmul_smul]
          exact Submodule.smul_mem _ c hy
      have h₁ : P (x-P x) = 0 := by simp [hP]
      have h₂ : P (P x) = P x := hP x
      rw [show x = (x-P x)+P x by abel, TensorProduct.add_tmul]
      exact Submodule.add_mem _ (h _ (Or.inl h₁)) (h _ (Or.inr h₂))

private theorem splitTensor_eigen (P : Module.End K M) (n : ℕ) {z : tensorPower K M n}
    (hz : SplitTensor P n z) :
    ∃ k : ℕ, k ≤ n ∧
      tensorPowerEvenSum (LinearMap.id-P) n z = (k:K) • z ∧
      tensorPowerMap P n z = if k=0 then z else 0 := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [tensorPowerEvenSum],by simp [tensorPowerMap]⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := hz
    obtain ⟨k,hk,h₁,h₂⟩ := ih hy
    rcases hx with hx | hx
    · refine ⟨k+1,by omega,?_,?_⟩
      · change (TensorProduct.map (LinearMap.id - P) LinearMap.id +
          TensorProduct.map LinearMap.id (tensorPowerEvenSum (LinearMap.id-P) n) :
          Module.End K (M ⊗[K] tensorPower K M n)) (x ⊗ₜ[K] y) = _
        rw [LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul]
        simp [hx,h₁,TensorProduct.tmul_smul,add_smul,add_comm]
      · change TensorProduct.map P (tensorPowerMap P n) (x ⊗ₜ[K] y) = _
        rw [TensorProduct.map_tmul,hx,TensorProduct.zero_tmul,ite_eq_right (Nat.succ_ne_zero k)]
    · refine ⟨k,by omega,?_,?_⟩
      · change (TensorProduct.map (LinearMap.id-P) LinearMap.id +
          TensorProduct.map LinearMap.id (tensorPowerEvenSum (LinearMap.id-P) n) :
          Module.End K (M ⊗[K] tensorPower K M n)) (x ⊗ₜ[K] y) = _
        rw [LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul]
        simp [hx,h₁,TensorProduct.tmul_smul]
      · change TensorProduct.map P (tensorPowerMap P n) (x ⊗ₜ[K] y) = _
        rw [TensorProduct.map_tmul,hx,h₂]
        split_ifs <;> simp

def reciprocalPolynomial (K : Type) [Field K] (n : ℕ) : K[X] :=
  Lagrange.interpolate Finset.univ (fun i : Fin (n+1) => (i.val:K)) (fun i => (i.val:K)⁻¹)

private theorem reciprocalPolynomial_eval (n k : ℕ) (hk : k ≤ n) :
    (reciprocalPolynomial K n).eval (k:K) = (k:K)⁻¹ := by
  have hi : Set.InjOn (fun i : Fin (n+1) => (i.val:K)) (↑(Finset.univ : Finset (Fin (n+1)))) := by
    intro i _ j _ h
    exact Fin.ext (Nat.cast_injective h)
  exact Lagrange.eval_interpolate_at_node (fun i : Fin (n+1) => (i.val:K)⁻¹) hi (Finset.mem_univ (⟨k,by omega⟩ : Fin (n+1)))

omit [CharZero K] in
private theorem aeval_end_on_eigen {N : Module.End K M} (q : K[X]) (z : M) (k : K)
    (hz : N z = k • z) : Polynomial.aeval N q z = q.eval k • z := by
  have hp (n : ℕ) : (N^n) z = (k^n) • z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,hz,smul_smul,pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp' hq' => simp [hp',hq',add_smul]
  | monomial n c =>
    simp [Polynomial.aeval_monomial,Polynomial.eval_monomial,Module.End.mul_apply,hp,smul_smul,mul_comm]

/-- The number operator for the factors complementary to a projector has a
polynomial inverse on the kernel of the all-factor projector. -/
theorem tensorPower_numberOperator_inverse (P : Module.End K M) (hP : ∀ x, P (P x) = P x)
    (n : ℕ) :
    let N := tensorPowerEvenSum (LinearMap.id-P) n
    N * Polynomial.aeval N (reciprocalPolynomial K n) = 1 - tensorPowerMap P n := by
  dsimp only
  let N := tensorPowerEvenSum (LinearMap.id-P) n
  apply LinearMap.ext
  intro z
  have hz : z ∈ Submodule.span K {w | SplitTensor P n w} := by
    rw [span_splitTensor P hP n]
    trivial
  refine Submodule.span_induction (p:=fun z _ =>
    (N * Polynomial.aeval N (reciprocalPolynomial K n)) z = (1 - tensorPowerMap P n) z)
    ?_ ?_ ?_ ?_ hz
  · intro w hw
    obtain ⟨k,hk,he,hProj⟩ := splitTensor_eigen P n hw
    change N w = (k:K) • w at he
    rw [Module.End.mul_apply,aeval_end_on_eigen _ _ _ he,reciprocalPolynomial_eval _ _ hk,
      map_smul,he,smul_smul]
    simp only [LinearMap.sub_apply,Module.End.one_apply,hProj]
    by_cases h : k=0
    · simp [h]
    · simp [h]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add,hx,hy]
  · intro c x _ hx
    simp only [map_smul,hx]


omit [CharZero K] in
theorem commute_aeval_end {N T : Module.End K M} (h : Commute T N) (q : K[X]) :
    Commute T (Polynomial.aeval N q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial d c =>
    rw [Polynomial.aeval_monomial]
    have hc : Commute T (algebraMap K (Module.End K M) c) := (Algebra.commutes c T).symm
    exact hc.mul_right (h.pow_right d)

omit [CharZero K] in
private theorem commute_anticommutator_of_square_zero {D H : Module.End K M} (h : D*D=0) :
    Commute D (D*H+H*D) := by
  show D*(D*H+H*D) = (D*H+H*D)*D
  rw [mul_add,add_mul,← mul_assoc D D H,mul_assoc H D D,h,zero_mul,mul_zero,
    zero_add,add_zero,mul_assoc]

/-- The graded contraction given by the polynomial inverse of the number operator. -/
def tensorPowerContraction (p h P : Module.End K M) (n : ℕ) : Module.End K (tensorPower K M n) :=
  tensorPowerOddSum p h n * Polynomial.aeval
    (tensorPowerEvenSum (LinearMap.id-P) n) (reciprocalPolynomial K n)

/-- A split graded differential induces a contraction on each tensor power.
The contraction commutes with signed adjacent transpositions. -/
theorem tensorPower_contraction [Invertible (2 : K)]
    (p d h P : Module.End K M) (hp : ∀ x, p (p x) = x)
    (hd : ∀ x, d (p x) = -p (d x)) (hh : ∀ x, h (p x) = -p (h x))
    (hd₂ : ∀ x, d (d x) = 0) (hP : ∀ x, P (P x) = P x)
    (hc : d.comp h + h.comp d = LinearMap.id-P) (n : ℕ) :
    let D := tensorPowerOddSum p d (n+1)
    let H := tensorPowerContraction p h P (n+1)
    D*H+H*D = 1 - tensorPowerMap P (n+1) ∧
    ∀ i : Fin n, Commute (tensorAdjacentSwap p n i) H := by
  let D := tensorPowerOddSum p d (n+1)
  let H := tensorPowerOddSum p h (n+1)
  let N := tensorPowerEvenSum (LinearMap.id-P) (n+1)
  let Q := Polynomial.aeval N (reciprocalPolynomial K (n+1))
  have hN : D*H+H*D = N := by
    change (tensorPowerOddSum p d (n+1)).comp (tensorPowerOddSum p h (n+1)) +
      (tensorPowerOddSum p h (n+1)).comp (tensorPowerOddSum p d (n+1)) = _
    rw [tensorPowerOddSum_anticommutator _ _ _ hp hd hh,hc]
  have hD₂ : D*D = 0 := tensorPowerOddSum_squared_zero p d hd hd₂ (n+1)
  have hDQ : Commute D Q := by
    apply commute_aeval_end
    rw [← hN]
    exact commute_anticommutator_of_square_zero hD₂
  constructor
  · change D*(H*Q) + (H*Q)*D = _
    rw [← mul_assoc D H Q, mul_assoc H Q D, ← hDQ.eq, ← mul_assoc H D Q, ← add_mul,hN]
    exact tensorPower_numberOperator_inverse P hP (n+1)
  · intro i
    have h₁ : Commute (tensorAdjacentSwap p n i) D :=
      tensorAdjacentSwap_tensorOddSum p d hp hd n i
    have h₂ : Commute (tensorAdjacentSwap p n i) H :=
      tensorAdjacentSwap_tensorOddSum p h hp hh n i
    have h₃ : Commute (tensorAdjacentSwap p n i) N := hN ▸
      (h₁.mul_right h₂).add_right (h₂.mul_right h₁)
    exact h₂.mul_right (commute_aeval_end h₃ _)

/-- Graded alternating tensors are the simultaneous negative eigenspace
of the signed adjacent transpositions. -/
def gradedAlternatingTensors [Invertible (2 : K)] (p : Module.End K M) (n : ℕ) :
    Submodule K (tensorPower K M (n+1)) where
  carrier := {x | ∀ i : Fin n, tensorAdjacentSwap p n i x = -x}
  zero_mem' i := by simp
  add_mem' := by intro x y hx hy i; simp [hx i,hy i,add_comm]
  smul_mem' := by intro c x hx i; simp [hx i]

/-- A closed alternating tensor killed by the projection onto homology
admits an alternating primitive. -/
theorem tensorPower_alternating_lift [Invertible (2 : K)]
    (p d h P : Module.End K M) (hp : ∀ x, p (p x) = x)
    (hd : ∀ x, d (p x) = -p (d x)) (hh : ∀ x, h (p x) = -p (h x))
    (hd₂ : ∀ x, d (d x) = 0) (hP : ∀ x, P (P x) = P x)
    (hc : d.comp h + h.comp d = LinearMap.id-P) (n : ℕ)
    (x : tensorPower K M (n+1)) (hx : x ∈ gradedAlternatingTensors p n)
    (hclosed : tensorPowerOddSum p d (n+1) x = 0)
    (hzero : tensorPowerMap P (n+1) x = 0) :
    ∃ y ∈ gradedAlternatingTensors p n, tensorPowerOddSum p d (n+1) y = x := by
  obtain ⟨hH,hS⟩ := tensorPower_contraction p d h P hp hd hh hd₂ hP hc n
  let H := tensorPowerContraction p h P (n+1)
  refine ⟨H x,?_,?_⟩
  · intro i
    have comm := DFunLike.congr_fun (hS i).eq x
    change tensorAdjacentSwap p n i (H x) = H (tensorAdjacentSwap p n i x) at comm
    rw [comm,hx i,map_neg]
  · have he := DFunLike.congr_fun hH x
    simpa [Module.End.mul_apply,hclosed,hzero] using he

end
end Foulkes.MarkedBinary
