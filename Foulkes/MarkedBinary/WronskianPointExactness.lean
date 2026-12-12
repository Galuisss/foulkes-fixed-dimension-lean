import Foulkes.MarkedBinary.WronskianAugmentMatrix
import Foulkes.MarkedBinary.TensorPowerMap
import Foulkes.MarkedBinary.TensorDetDual
import Foulkes.MarkedBinary.WronskianPivotCriterion

namespace Foulkes.MarkedBinary

open Module Matrix TensorProduct
open scoped Classical TensorProduct
noncomputable section

set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [CharZero K] [Invertible (2 : K)]
variable {n : ℕ}

private abbrev U := WronskianInput K (n+3)
private abbrev V := WronskianOutput K (n+3)
private abbrev W := Fin (n+2) → K
private abbrev M := WronskianChain K (n+3)

open ThreeTermSpace

private def projectChain (D : V (K:=K) (n:=n) →ₗ[K] W (K:=K) (n:=n)) :
    M (K:=K) (n:=n) →ₗ[K] W (K:=K) (n:=n) :=
  D.comp (LinearMap.fst K _ _)

private def includeChain (C₀ : W (K:=K) (n:=n) →ₗ[K] V (K:=K) (n:=n)) :
    W (K:=K) (n:=n) →ₗ[K] M (K:=K) (n:=n) where
  toFun z := (C₀ z,0,0)
  map_add' z z' := by simp
  map_smul' c z := by simp

omit [CharZero K] [Invertible (2 : K)] in
private theorem includeChain_grading_zero (C₀ : W (K:=K) (n:=n) →ₗ[K] V (K:=K) (n:=n)) :
    grading.comp (includeChain C₀) = 0 := by
  apply LinearMap.ext
  intro z
  change (0,0,(2:K)*0) = 0
  simp

private theorem tensorProject_alternating (D : V (K:=K) (n:=n) →ₗ[K] W (K:=K) (n:=n))
    (u : WronskianTensorSpace K (n+3) n 0) :
    tensorPowerLinear (projectChain D) (n+1) u.val ∈ DetDual.Alt K n :=
  tensorPowerLinear_mem_alternating parity LinearMap.id (projectChain D) (fun _ => rfl) n u.val u.property.1

private theorem tensorInclude_degree_zero (C₀ : W (K:=K) (n:=n) →ₗ[K] V (K:=K) (n:=n))
    (u : DetDual.Alt K n) :
    tensorPowerLinear (includeChain C₀) (n+1) u.val ∈ WronskianTensorSpace K (n+3) n 0 := by
  change tensorPowerLinear (includeChain C₀) (n+1) u.val ∈
    tensorChainDegree (K:=K) (M:=M (K:=K) (n:=n)) parity grading n 0
  apply (mem_tensorChainDegree (K:=K) (M:=M (K:=K) (n:=n)) parity grading n 0 _).mpr
  refine ⟨tensorPowerLinear_mem_alternating LinearMap.id parity (includeChain C₀) ?_ n u.val u.property,?_⟩
  · intro z
    change (C₀ z,(0:U (K:=K) (n:=n)),(0:K)) = (C₀ z,-0,0)
    simp
  · have he := DFunLike.congr_fun
      (tensorPowerEvenSum_comp_tensorPowerLinear_zero (includeChain C₀) grading
        (includeChain_grading_zero C₀) (n+1)) u.val
    simpa only [LinearMap.comp_apply,LinearMap.zero_apply,Nat.cast_zero,zero_smul] using he

private theorem wronskianTensorDegreeZero_closed
    (x : U (K:=K) (n:=n)) (u : WronskianTensorSpace K (n+3) n 0) :
    tensorPowerOddSum parity (wronskianChainDifferential x) (n+1) u.val = 0 := by
  let bU := Pi.basisFun K (Fin (n+4))
  let bV := Pi.basisFun K (Fin (2*(n+3)-1))
  let B := threeTermBasis bU bV
  let G := tensorPowerEvenSum (grading : Module.End K (M (K:=K) (n:=n))) (n+1)
  let D := tensorPowerOddSum parity (wronskianChainDifferential x) (n+1)
  have hGu : G u.val = 0 := by
    have he : u.val ∈ LinearMap.ker (G - ((0:ℕ):K) • LinearMap.id) := u.property.2
    rw [Nat.cast_zero,zero_smul,sub_zero] at he
    exact LinearMap.mem_ker.mp he
  have h' : G*D-D*G = (-1:K) • D := tensorPowerOddSum_degree_shift _ _ _ _
    grading_commutes_parity (by
      have h := grading_differential (coefficientLine x) (wronskianMatrix x).toLin'
      have hs : ((-1:K) • wronskianChainDifferential x) = -wronskianChainDifferential x := by
        apply LinearMap.ext
        intro w
        simp
      rw [hs]
      exact h) (n+1)
  have he := DFunLike.congr_fun h' u.val
  simp only [LinearMap.sub_apply,Module.End.mul_apply,hGu,map_zero,sub_zero,
    neg_one_smul] at he
  change tensorPowerEvenSum grading (n+1) (D u.val) = -(D u.val) at he
  rw [grading_eq_letterDegreeOperator bU bV] at he
  exact tensorWordDegree_neg_one_eq_zero B basisLetterDegree he

omit [CharZero K] [Invertible (2 : K)] in
theorem wronskianAugmentAt_factor (x : U (K:=K) (n:=n))
    (v : Fin (n+4)) (hv : x v ≠ 0)
    (C₀ : W (K:=K) (n:=n) →ₗ[K] V (K:=K) (n:=n)) (D : V (K:=K) (n:=n) →ₗ[K] W (K:=K) (n:=n))
    (H : V (K:=K) (n:=n) →ₗ[K] U (K:=K) (n:=n))
    (hC : ∀ z, C₀ (D z) = z-(wronskianMatrix x).toLin' (H z))
    (hdet : (rawPointAugmentation (wronskianAugmentIndex n) (wronskianMatrix x) v
      (fun i => C₀ (Pi.single i 1))).det ≠ 0) :
    ∃ scale : K, scale ≠ 0 ∧ ∀ u : tensorPower K (M (K:=K) (n:=n)) (n+1),
      ∀ z : V (K:=K) (n:=n), wronskianAugmentAt n x u z =
        scale * detPairing K n (tensorPowerLinear (projectChain D) (n+1) u) (D z) := by
  let J := universalWronskian K (n+3)
  have hxmap := universalWronskian_aeval x
  have hC' (z : V (K:=K) (n:=n)) :
      z = C₀ (D z) + J.map (MvPolynomial.aeval x) *ᵥ H z := by
    rw [hxmap,hC]
    change z = z - (wronskianMatrix x).toLin' (H z)+(wronskianMatrix x).toLin' (H z)
    abel
  have hdet' : (rawPointAugmentation (wronskianAugmentIndex n) (J.map (MvPolynomial.aeval x)) v
      (fun i => C₀ (Pi.single i 1))).det ≠ 0 := by
    change (rawPointAugmentation (wronskianAugmentIndex n)
      ((universalWronskian K (n+3)).map (MvPolynomial.aeval x)) v _).det ≠ 0
    rwa [hxmap]
  obtain ⟨scale,hscale,hscaleeq⟩ := pointAugmentation_factor (wronskianAugmentIndex n) J
    (universalWronskian_self (n+3)) x v hv C₀ D H hC' hdet'
  refine ⟨scale,hscale,?_⟩
  let pre : (W (K:=K) (n:=n) →ₗ[K] K) →ₗ[K] (V (K:=K) (n:=n) →ₗ[K] K) :=
    { toFun := fun f => f.comp D
      map_add' := fun f g => LinearMap.ext (fun z => rfl)
      map_smul' := fun a f => LinearMap.ext (fun z => rfl) }
  let T := (pre.comp (detPairing K n)).comp (tensorPowerLinear (projectChain D) (n+1))
  have h : wronskianAugmentAt n x = scale • T := by
    apply tensorPowerLift_ext
    intro u
    apply LinearMap.ext
    intro z
    simp only [T,pre,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    change wronskianAugmentAt n x (pureTensor (n+1) u) z =
      scale * detPairing K n (tensorPowerLinear (projectChain D) (n+1) (pureTensor (n+1) u)) (D z)
    rw [wronskianAugmentAt_pure,hscaleeq,tensorPowerLinear_pure,detPairing,tensorPowerLift_pureTensor,
      MultilinearMap.curryRight_apply]
    have he : D ∘ Fin.snoc (fun i => (u i).1) z =
        Fin.snoc (projectChain D ∘ u) (D z) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [projectChain]
    rw [he]
    rfl
  intro u z
  rw [h]
  simp only [T,pre,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
  rfl

/-- The augmentation on the degree-zero fiber and the adjacent differential. -/
def pointAugmentRestricted (n : ℕ) (x : WronskianInput K (n+3)) :
    WronskianTensorSpace K (n+3) n 0 →ₗ[K] (WronskianOutput K (n+3) →ₗ[K] K) :=
  (wronskianAugmentAt n x).comp (WronskianTensorSpace K (n+3) n 0).subtype

theorem wronskianPoint_aug_exact_with_complement (x : U (K:=K) (n:=n))
    (v : Fin (n+4)) (hv : x v ≠ 0)
    (L : U (K:=K) (n:=n) →ₗ[K] K) (H : V (K:=K) (n:=n) →ₗ[K] U (K:=K) (n:=n))
    (C₀ : W (K:=K) (n:=n) →ₗ[K] V (K:=K) (n:=n)) (D : V (K:=K) (n:=n) →ₗ[K] W (K:=K) (n:=n))
    (hL : ∀ c, L (coefficientLine x c) = c)
    (hH : ∀ u, H ((wronskianMatrix x).toLin' u) + coefficientLine x (L u) = u)
    (hCD : ∀ z, C₀ (D z) = z-(wronskianMatrix x).toLin' (H z))
    (hDC : ∀ z, D (C₀ z)=z) (hDJ : ∀ y, D ((wronskianMatrix x).toLin' y)=0)
    (hdet : (rawPointAugmentation (wronskianAugmentIndex n) (wronskianMatrix x) v
      (fun i => C₀ (Pi.single i 1))).det ≠ 0) :
    (∀ f : V (K:=K) (n:=n) →ₗ[K] K,
      f.comp (wronskianMatrix x).toLin'=0 ↔
        f ∈ LinearMap.range (pointAugmentRestricted n x)) ∧
    LinearMap.ker (pointAugmentRestricted n x) =
      LinearMap.range (wronskianTensorDifferential x n 0) := by
  let J := (wronskianMatrix x).toLin'
  let A := coefficientLine x
  let Q := projection J H
  let π := projectChain D
  let ι := includeChain C₀
  let Tπ := tensorPowerLinear π (n+1)
  let Tι := tensorPowerLinear ι (n+1)
  let U₀ := WronskianTensorSpace K (n+3) n 0
  let P := pointAugmentRestricted n x
  have hA (c : K) : J (A c) = 0 := by
    change wronskianMatrix x *ᵥ (c • x) = 0
    rw [Matrix.mulVec_smul,wronskianMatrix_mulVec_self,smul_zero]
  have hπι : π.comp ι = LinearMap.id := by
    apply LinearMap.ext
    intro z
    exact hDC z
  have hιπ : ι.comp π = Q := by
    apply LinearMap.ext
    intro z
    change (C₀ (D z.1),(0:U (K:=K) (n:=n)),(0:K)) = (z.1-J (H z.1),0,0)
    rw [hCD]
  have hTπι : Tπ.comp Tι = LinearMap.id := by
    rw [← tensorPowerLinear_comp,hπι,tensorPowerLinear_id]
  have hTιπ : Tι.comp Tπ = tensorPowerMap Q (n+1) := by
    rw [← tensorPowerLinear_comp,hιπ,tensorPowerLinear_eq_tensorPowerMap]
  obtain ⟨scale,hscale,hP⟩ := wronskianAugmentAt_factor x v hv C₀ D H hCD hdet
  let F := (detPairing K n).comp (DetDual.Alt K n).subtype
  have Fbij : Function.Bijective F := detPairing_alternating_bijective K n
  have hproj (u : U₀) : Tπ u.val ∈ DetDual.Alt K n := tensorProject_alternating D u
  have hιu (u : DetDual.Alt K n) : Tι u.val ∈ U₀ := tensorInclude_degree_zero C₀ u
  constructor
  · intro f
    constructor
    · intro hf
      have hf' (z : U (K:=K) (n:=n)) : f (J z) = 0 := DFunLike.congr_fun hf z
      obtain ⟨u,hu⟩ := Fbij.surjective ((scale⁻¹) • f.comp C₀)
      refine ⟨⟨Tι u.val,hιu u⟩,?_⟩
      apply LinearMap.ext
      intro z
      change wronskianAugmentAt n x (Tι u.val) z = f z
      rw [hP]
      have ht : Tπ (Tι u.val) = u.val := by
        change (Tπ.comp Tι) u.val = (LinearMap.id : Module.End K (tensorPower K (W (K:=K) (n:=n)) (n+1))) u.val
        rw [hTπι]
      change scale * detPairing K n (Tπ (Tι u.val)) (D z) = f z
      rw [ht]
      have he := DFunLike.congr_fun hu (D z)
      change detPairing K n u.val (D z) = scale⁻¹*f (C₀ (D z)) at he
      rw [he,← mul_assoc,mul_inv_cancel₀ hscale,one_mul,hCD,map_sub,hf',sub_zero]
    · rintro ⟨u,rfl⟩
      apply LinearMap.ext
      intro z
      change wronskianAugmentAt n x u.val (J z) = 0
      rw [hP,hDJ,map_zero,mul_zero]
  · ext u
    constructor
    · intro hu
      have hz (z : V (K:=K) (n:=n)) : wronskianAugmentAt n x u.val z = 0 := by
        have he : P u = 0 := LinearMap.mem_ker.mp hu
        exact congrArg (fun f : V (K:=K) (n:=n) →ₗ[K] K => f z) he
      have hFz : F (⟨Tπ u.val,hproj u⟩ : DetDual.Alt K n) = F 0 := by
        have hFzero : F (⟨Tπ u.val,hproj u⟩ : DetDual.Alt K n) = 0 := by
          apply LinearMap.ext
          intro z
          have he := hz (C₀ z)
          rw [hP,hDC] at he
          change detPairing K n (Tπ u.val) z = 0
          exact (mul_eq_zero.mp he).resolve_left hscale
        rw [hFzero,map_zero]
      have hTalt : (⟨Tπ u.val,hproj u⟩ : DetDual.Alt K n) = 0 := Fbij.injective hFz
      have hT : Tπ u.val=0 := congrArg Subtype.val hTalt
      have hQ : tensorPowerMap Q (n+1) u.val = 0 := by
        rw [← hTιπ,LinearMap.comp_apply,hT,map_zero]
      have hclosed := wronskianTensorDegreeZero_closed x u
      obtain ⟨z,hz,hDz⟩ := tensorChainDegree_lift (K:=K) (M:=M (K:=K) (n:=n))
        parity grading (wronskianChainDifferential x)
        (reverse L H) Q parity_involution (differential_odd _ _) (reverse_odd _ _)
        (wronskianChainDifferential_squared x) (projection_idempotent A J L H hA hH)
        (differential_reverse A J L H hL hH) grading_commutes_parity
        (grading_differential A J) (grading_reverse L H) n 0 u.val u.property
        hclosed hQ
      exact ⟨⟨z,hz⟩,Subtype.ext hDz⟩
    · rintro ⟨u,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro z
      have hd : π.comp (wronskianChainDifferential x) = 0 := by
        apply LinearMap.ext
        intro y
        exact hDJ y.2.1
      have hzero := DFunLike.congr_fun
        (tensorPowerLinear_comp_oddSum_zero π parity (wronskianChainDifferential x) hd (n+1)) u.val
      change wronskianAugmentAt n x (tensorPowerOddSum parity (wronskianChainDifferential x) (n+1) u.val) z = 0
      rw [hP]
      change scale * detPairing K n (Tπ (tensorPowerOddSum parity (wronskianChainDifferential x) (n+1) u.val)) (D z) = 0
      change Tπ (tensorPowerOddSum parity (wronskianChainDifferential x) (n+1) u.val) = 0 at hzero
      rw [hzero,map_zero,LinearMap.zero_apply,mul_zero]


/-- The determinant augmentation identifies the degree-zero homology with
the annihilator of the Wronskian image. -/
theorem wronskianPoint_aug_exact (x : U (K:=K) (n:=n)) (hx : x ≠ 0) :
    (∀ f : V (K:=K) (n:=n) →ₗ[K] K,
      f.comp (wronskianMatrix x).toLin'=0 ↔
        f ∈ LinearMap.range (pointAugmentRestricted n x)) ∧
    LinearMap.ker (pointAugmentRestricted n x) =
      LinearMap.range (wronskianTensorDifferential x n 0) := by
  have hnv : ¬ ∀ v, x v=0 := by intro h; exact hx (funext h)
  obtain ⟨v,hv⟩ := not_forall.mp hnv
  obtain ⟨L,H,C₀,D,hL,hH,hCD,hDC,hDJ⟩ := wronskian_fiber_complement n x hx
  have hdet := wronskian_pivot_criterion n x v hv C₀ D hDC hDJ (wronskianAugmentIndex n)
    (rawPointAugmentation (wronskianAugmentIndex n) (wronskianMatrix x) v (fun i => C₀ (Pi.single i 1)))
    (rawPointAugmentation_mulVec _ _ _ _)
  exact wronskianPoint_aug_exact_with_complement x v hv L H C₀ D hL hH hCD hDC hDJ hdet

end
end Foulkes.MarkedBinary
