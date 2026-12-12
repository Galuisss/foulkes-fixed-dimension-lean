import Foulkes.MarkedBinary.WronskianPointExactness
import Foulkes.MarkedBinary.FiberDescent
import Foulkes.MarkedBinary.SyzygyBound
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Foulkes.MarkedBinary

open Module Matrix MvPolynomial
open scoped Classical
noncomputable section

set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Invertible (2 : K)]

omit [IsAlgClosed K] [CharZero K] [Invertible (2 : K)] in
private theorem toMatrix_coordinate_apply {M N I J : Type}
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (a : Basis I K M) (b : Basis J K N) (F : M →ₗ[K] N) (u : I → K) :
    (LinearMap.toMatrix a b F).toLin' u = b.equivFun (F (a.equivFun.symm u)) := by
  change LinearMap.toMatrix a b F *ᵥ u = _
  have he := LinearMap.toMatrix_mulVec_repr a b F (a.equivFun.symm u)
  change LinearMap.toMatrix a b F *ᵥ a.equivFun (a.equivFun.symm u) = _ at he
  rwa [LinearEquiv.apply_symm_apply] at he

omit [IsAlgClosed K] [CharZero K] [Invertible (2 : K)] in
private theorem toMatrix_coordinate_exact {M N P I J L : Type}
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N] [AddCommMonoid P] [Module K P]
    [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]
    (a : Basis I K M) (b : Basis J K N) (c : Basis L K P)
    (F : N →ₗ[K] P) (G : M →ₗ[K] N) (h : LinearMap.ker F = LinearMap.range G) :
    LinearMap.ker (LinearMap.toMatrix b c F).toLin' =
      LinearMap.range (LinearMap.toMatrix a b G).toLin' := by
  ext u
  constructor
  · intro hu
    have he := LinearMap.mem_ker.mp hu
    rw [toMatrix_coordinate_apply] at he
    have hF : F (b.equivFun.symm u) = 0 := c.equivFun.injective (by simpa using he)
    have hv : b.equivFun.symm u ∈ LinearMap.range G := h ▸ LinearMap.mem_ker.mpr hF
    obtain ⟨v,hv⟩ := hv
    refine ⟨a.equivFun v,?_⟩
    rw [toMatrix_coordinate_apply,LinearEquiv.symm_apply_apply,hv,LinearEquiv.apply_symm_apply]
  · rintro ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [toMatrix_coordinate_apply,toMatrix_coordinate_apply,LinearEquiv.symm_apply_apply]
    have he : F (G (a.equivFun.symm v))=0 :=
      LinearMap.mem_ker.mp (h.symm ▸ LinearMap.mem_range_self _ _)
    rw [he,map_zero]

private def augBasisInput (n : ℕ) := (Pi.basisFun K (Fin (n+4))).dualBasis
private def augBasisOutput (n : ℕ) := (Pi.basisFun K (Fin (2*(n+3)-1))).dualBasis

omit [IsAlgClosed K] [CharZero K] in
private theorem wronskianAugmentMatrix_aeval (n : ℕ) (x : WronskianInput K (n+3)) :
    (wronskianAugmentMatrix (K:=K) n).map (aeval x) =
      LinearMap.toMatrix (wronskianTensorBasis (n+3) n 0) (augBasisOutput (K:=K) n)
        (pointAugmentRestricted n x) := by
  apply Matrix.ext
  intro i j
  simp only [wronskianAugmentMatrix,Matrix.map_apply,Matrix.of_apply,LinearMap.toMatrix_apply,
    augBasisOutput,Module.Basis.dualBasis_repr,Pi.basisFun_apply,pointAugmentRestricted,LinearMap.comp_apply,
    Submodule.subtype_apply]
  exact (wronskianAugmentAt_aeval n x _ _).symm

omit [IsAlgClosed K] [CharZero K] [Invertible (2 : K)] in
omit [IsAlgClosed K] [CharZero K] [Invertible (2 : K)] in
private theorem topDualMatrix_aeval (n : ℕ) (x : WronskianInput K (n+3)) :
    (universalWronskian K (n+3)).transpose.map (aeval x) =
      LinearMap.toMatrix (augBasisOutput (K:=K) n) (augBasisInput (K:=K) n)
        (Module.Dual.transpose (R:=K) (wronskianMatrix x).toLin') := by
  change ((universalWronskian K (n+3)).map (aeval x)).transpose = _
  rw [universalWronskian_aeval,augBasisOutput,augBasisInput,LinearMap.toMatrix_transpose]
  apply Matrix.ext
  intro j i
  simp only [Matrix.transpose_apply,LinearMap.toMatrix_apply,Pi.basisFun_apply]
  rw [Matrix.toLin'_apply,Matrix.mulVec_single_one]
  rfl

private def rowIndex (K : Type) [Field K] [Invertible (2 : K)] (n : ℕ) : ℕ → Type
  | 0 => Fin (n+4)
  | 1 => Fin (2*(n+3)-1)
  | k+2 => Fin (Module.finrank K (WronskianTensorSpace K (n+3) n k))

private instance rowIndexFintype (n : ℕ) : ∀ j, Fintype (rowIndex K n j)
  | 0 => inferInstanceAs (Fintype (Fin (n+4)))
  | 1 => inferInstanceAs (Fintype (Fin (2*(n+3)-1)))
  | k+2 => inferInstanceAs (Fintype (Fin (Module.finrank K (WronskianTensorSpace K (n+3) n k))))

private instance rowIndexDecidableEq (n : ℕ) : ∀ j, DecidableEq (rowIndex K n j)
  | 0 => inferInstanceAs (DecidableEq (Fin (n+4)))
  | 1 => inferInstanceAs (DecidableEq (Fin (2*(n+3)-1)))
  | k+2 => inferInstanceAs (DecidableEq (Fin (Module.finrank K (WronskianTensorSpace K (n+3) n k))))

private def rowDegree (n d : ℕ) : ℕ → ℤ
  | 0 => (d:ℤ)+1
  | 1 => d
  | k+2 => (d:ℤ)-(n+2)-k

private def complexMatrix (n : ℕ) : ∀ j,
    Matrix (rowIndex K n j) (rowIndex K n (j+1)) (CoefficientRing K (n+3))
  | 0 => (universalWronskian K (n+3)).transpose
  | 1 => wronskianAugmentMatrix (K:=K) n
  | k+2 => wronskianPolynomialDifferential (K:=K) (n+3) n k

omit [IsAlgClosed K] in
private theorem complexMatrix_fiberExact (n j : ℕ) (x : WronskianInput K (n+3)) (hx : x ≠ 0) :
    LinearMap.ker ((complexMatrix (K:=K) n j).map (aeval x)).toLin' =
      LinearMap.range ((complexMatrix (K:=K) n (j+1)).map (aeval x)).toLin' := by
  rcases j with _ | _ | j
  · change LinearMap.ker ((universalWronskian K (n+3)).transpose.map (aeval x)).toLin' =
      LinearMap.range ((wronskianAugmentMatrix (K:=K) n).map (aeval x)).toLin'
    rw [topDualMatrix_aeval,wronskianAugmentMatrix_aeval]
    let A := Module.Dual.transpose (R:=K) (wronskianMatrix x).toLin'
    let B := pointAugmentRestricted n x
    have hAB : LinearMap.ker A = LinearMap.range B := by
      ext f
      exact (wronskianPoint_aug_exact x hx).1 f
    have he := toMatrix_coordinate_exact (K:=K) (wronskianTensorBasis (n+3) n 0)
      (augBasisOutput n) (augBasisInput n) A B hAB
    exact he
  · change LinearMap.ker ((wronskianAugmentMatrix (K:=K) n).map (aeval x)).toLin' =
      LinearMap.range ((wronskianPolynomialDifferential (K:=K) (n+3) n 0).map (aeval x)).toLin'
    rw [wronskianAugmentMatrix_aeval,wronskianPolynomialDifferential_aeval]
    exact toMatrix_coordinate_exact (wronskianTensorBasis (n+3) n 1) (wronskianTensorBasis (n+3) n 0)
      (augBasisOutput n) _ _ (wronskianPoint_aug_exact x hx).2
  · change LinearMap.ker ((wronskianPolynomialDifferential (K:=K) (n+3) n j).map (aeval x)).toLin' =
      LinearMap.range ((wronskianPolynomialDifferential (K:=K) (n+3) n (j+1)).map (aeval x)).toLin'
    rw [wronskianPolynomialDifferential_aeval,wronskianPolynomialDifferential_aeval]
    let A := wronskianTensorDifferential x n j
    let B := wronskianTensorDifferential x n (j+1)
    have hAB : LinearMap.ker A = LinearMap.range B := by
      ext u
      constructor
      · exact fun h => wronskianTensorDifferential_exact x hx u (LinearMap.mem_ker.mp h)
      · rintro ⟨v,rfl⟩
        exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (wronskianTensorDifferential_squared x n j) v)
    have he := toMatrix_coordinate_exact (K:=K) (wronskianTensorBasis (n+3) n (j+2))
      (wronskianTensorBasis (n+3) n (j+1)) (wronskianTensorBasis (n+3) n j) A B hAB
    exact he

omit [IsAlgClosed K] [CharZero K] in
private theorem complexMatrix_homogeneous (n d j : ℕ) (i k) :
    AffineCech.LaurentHomogeneous (rowDegree n d j-rowDegree n d (j+1))
      (AffineCech.inLaurent (complexMatrix (K:=K) n j i k)) := by
  rcases j with _ | _ | j
  · have he : rowDegree n d 0-rowDegree n d 1 = 1 := by simp [rowDegree]
    rw [he]
    exact AffineCech.inLaurent_homogeneous (universalWronskian_homogeneous (n+3) k i)
  · have he : rowDegree n d 1-rowDegree n d 2 = (n+2 : ℤ) := by simp [rowDegree]
    rw [he]
    exact AffineCech.inLaurent_homogeneous (wronskianAugmentMatrix_homogeneous n i k)
  · have he : rowDegree n d (j+2)-rowDegree n d (j+2+1) = 1 := by
      simp [rowDegree]
    rw [he]
    exact AffineCech.inLaurent_homogeneous (wronskianPolynomialDifferential_homogeneous (n+3) n j i k)

omit [IsAlgClosed K] [CharZero K] [Invertible (2 : K)] in
private theorem homogeneous_eval_zero {m d : ℕ} {p : MvPolynomial (Fin m) K}
    (hp : p.IsHomogeneous d) (hd : d ≠ 0) : aeval (0 : Fin m → K) p = 0 := by
  change MvPolynomial.eval (0 : Fin m → K) p = 0
  rw [MvPolynomial.eval_zero]
  exact hp.coeff_eq_zero (by simpa using hd.symm)

omit [IsAlgClosed K] [CharZero K] in
private theorem complexMatrix_eval_zero (n j : ℕ) :
    (complexMatrix (K:=K) n j).map (aeval (0 : WronskianInput K (n+3))) = 0 := by
  apply Matrix.ext
  intro i k
  rcases j with _ | _ | j
  · exact homogeneous_eval_zero (universalWronskian_homogeneous (K:=K) (n+3) k i) (by decide)
  · exact homogeneous_eval_zero (wronskianAugmentMatrix_homogeneous (K:=K) n i k) (by omega)
  · exact homogeneous_eval_zero (wronskianPolynomialDifferential_homogeneous (K:=K) (n+3) n j i k) (by decide)

private theorem complexMatrix_comp_zero (n j : ℕ) :
    complexMatrix (K:=K) n j * complexMatrix (K:=K) n (j+1) = 0 := by
  apply Matrix.ext
  intro i k
  apply MvPolynomial.funext
  intro x
  change ((complexMatrix (K:=K) n j * complexMatrix (K:=K) n (j+1)).map (aeval x)) i k=0
  rw [Matrix.map_mul (f:=aeval x)]
  by_cases hx : x=0
  · rw [hx,complexMatrix_eval_zero,Matrix.zero_mul]
    rfl
  · let A := (complexMatrix (K:=K) n j).map (aeval x)
    let B := (complexMatrix (K:=K) n (j+1)).map (aeval x)
    have he : A * B = 0 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,map_zero]
      apply LinearMap.ext
      intro q
      have hr : B.toLin' q ∈ LinearMap.range B.toLin' := ⟨q,rfl⟩
      have he : B.toLin' q ∈ LinearMap.ker A.toLin' := by
        rw [complexMatrix_fiberExact n j x hx]
        exact hr
      exact LinearMap.mem_ker.mp he
    exact congrFun (congrFun he i) k

private def wronskianResolution (n d : ℕ) : AffineCech.PolynomialResolution (Fin (n+4)) K (rowIndex K n) :=
  ⟨rowDegree n d,complexMatrix n,complexMatrix_homogeneous n d,complexMatrix_comp_zero n⟩

omit [IsAlgClosed K] in
private theorem wronskianResolution_top_injective (n : ℕ) (x : WronskianInput K (n+3)) (hx : x ≠ 0) :
    Function.Injective ((complexMatrix (K:=K) n (1+(n+2))).map (aeval x)).toLin' := by
  have hej : 1+(n+2)=(n+1)+2 := by omega
  rw [hej]
  change Function.Injective ((wronskianPolynomialDifferential (K:=K) (n+3) n (n+1)).map (aeval x)).toLin'
  rw [wronskianPolynomialDifferential_aeval]
  intro u v he
  let a := wronskianTensorBasis (K:=K) (n+3) n (n+2)
  let b := wronskianTensorBasis (K:=K) (n+3) n (n+1)
  let D := wronskianTensorDifferential x n (n+1)
  change (LinearMap.toMatrix a b D).toLin' u = (LinearMap.toMatrix a b D).toLin' v at he
  have h₁ := toMatrix_coordinate_apply (K:=K) a b D u
  have h₂ := toMatrix_coordinate_apply (K:=K) a b D v
  have he' : D (a.equivFun.symm u) = D (a.equivFun.symm v) :=
    b.equivFun.injective (h₁.symm.trans (he.trans h₂))
  exact a.equivFun.symm.injective (wronskianTensorDifferential_top_injective x hx he')

/-- The graded Wronskian resolution gives the homogeneous syzygy bound. -/
theorem universalWronskian_homogeneous_leftKernel_zero {b d : ℕ} (hb : 3 ≤ b) (hd : d+2 ≤ b)
    (φ : Fin (2*b-1) → MvPolynomial (Fin (b+1)) K) (hφ : ∀ i, (φ i).IsHomogeneous d)
    (hker : φ ᵥ* universalWronskian K b = 0) : φ=0 := by
  obtain ⟨n,rfl⟩ : ∃ n, b=n+3 := ⟨b-3,by omega⟩
  let P := wronskianResolution (K:=K) n d
  have hLift (j : ℕ) : P.toLaurentResolution.CanLift j :=
    P.canLift_of_fiber_exact j (complexMatrix_fiberExact n j)
  have hEnd : P.toLaurentResolution.EndsAt (1+(n+2)) :=
    P.endsAt_of_fiber_injective _ (wronskianResolution_top_injective n)
  have hPker : P.matrix 0 *ᵥ φ = 0 := by
    change (universalWronskian K (n+3)).transpose *ᵥ φ = 0
    rwa [Matrix.mulVec_transpose]
  have hneg : P.degree 2 < 0 := by
    dsimp [P,wronskianResolution,rowDegree]
    omega
  exact P.first_kernel_zero (n+2) (by simp; omega) hneg
    (fun j _ => hLift j) hEnd φ rfl hφ hPker

end

theorem universalWronskianSyzygyBound : UniversalWronskianSyzygyBound := by
  intro b d hb hd φ hφ hker
  let _ : Invertible (2:ℂ) := invertibleOfNonzero (by norm_num)
  exact universalWronskian_homogeneous_leftKernel_zero (by omega) (by omega) φ hφ hker

end Foulkes.MarkedBinary
