import Foulkes.MarkedBinary.ThreeTermHomotopy

namespace Foulkes.MarkedBinary

open Matrix
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- Exactness of matrices over a field supplies the middle contraction. -/
theorem matrix_contraction_of_exact (A : Matrix J I K) (B : Matrix I L K)
    (h : LinearMap.ker A.toLin' = LinearMap.range B.toLin') :
    ∃ H : Matrix L I K, ∃ G : Matrix I J K, B*H+G*A=1 := by
  let T := LinearMap.range B.toLin'
  let f : T →ₗ[K] I → K := T.subtype
  have hker : LinearMap.ker A.toLin' = LinearMap.range f :=
    h.trans (Submodule.range_subtype _).symm
  obtain ⟨L₀,G,hL,hG⟩ := exists_threeTerm_splitting f A.toLin'
    Subtype.val_injective hker
  obtain ⟨S,hS⟩ := (B.toLin'.rangeRestrict).exists_rightInverse_of_surjective
    B.toLin'.range_rangeRestrict
  let H := S.comp L₀
  refine ⟨H.toMatrix',G.toMatrix',?_⟩
  apply Matrix.toLin'.injective
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,
    Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  apply LinearMap.ext
  intro u
  have hSu := DFunLike.congr_fun hS (L₀ u)
  have hs : B.toLin' (H u) = f (L₀ u) := congrArg Subtype.val hSu
  simpa [hs,add_comm] using hG u

end
end Foulkes.MarkedBinary
