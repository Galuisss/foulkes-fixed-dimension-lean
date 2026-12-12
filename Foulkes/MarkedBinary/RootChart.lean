import Foulkes.MarkedBinary.RootVieta
import Foulkes.MarkedBinary.HomogeneousExtension
import Foulkes.MarkedBinary.SyzygyBound

namespace Foulkes.MarkedBinary.RootResidues
open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {b d : ℕ}
abbrev CoeffRing (b : ℕ) := MvPolynomial (Fin (b+1)) ℂ

def descend (b : ℕ) : CoeffRing b →ₐ[ℂ] CoeffRing b :=
  aeval fun i : Fin (b+1) => C ((-1:ℂ)^i.rev.val) * X i.rev

def ascend (b : ℕ) : CoeffRing b →ₐ[ℂ] CoeffRing b :=
  aeval fun i : Fin (b+1) => C ((-1:ℂ)^i.val) * X i.rev

theorem descend_homogeneous (p : CoeffRing b) (hp : p.IsHomogeneous d) :
    (descend b p).IsHomogeneous d := by
  simpa only [descend,one_mul] using hp.aeval
    (fun i : Fin (b+1) => C ((-1:ℂ)^i.rev.val)*X i.rev)
    (fun i => isHomogeneous_C_mul_X _ _)

theorem ascend_homogeneous (p : CoeffRing b) (hp : p.IsHomogeneous d) :
    (ascend b p).IsHomogeneous d := by
  simpa only [ascend,one_mul] using hp.aeval
    (fun i : Fin (b+1) => C ((-1:ℂ)^i.val)*X i.rev)
    (fun i => isHomogeneous_C_mul_X _ _)

theorem descend_ascend : (descend b).comp (ascend b) = AlgHom.id _ _ := by
  ext i
  simp only [AlgHom.comp_apply,descend,ascend,aeval_X,map_mul,aeval_C,Fin.rev_rev,
    AlgHom.id_apply,algebraMap_eq]
  rw [← mul_assoc,← map_mul,← mul_pow]
  simp

theorem ascend_descend : (ascend b).comp (descend b) = AlgHom.id _ _ := by
  ext i
  simp only [AlgHom.comp_apply,descend,ascend,aeval_X,map_mul,aeval_C,Fin.rev_rev,
    AlgHom.id_apply,algebraMap_eq]
  rw [← mul_assoc,← map_mul,← mul_pow]
  simp

def elementary (b : ℕ) : RootRing (Fin b) →ₐ[ℂ] RootRing (Fin b) :=
  aeval fun i : Fin b => esymm (Fin b) ℂ (i.val+1)

theorem elementary_injective : Function.Injective (elementary b) := by
  intro p q he
  apply (esymmAlgHom_fin_bijective ℂ b).injective
  apply Subtype.ext
  rw [esymmAlgHom_apply,esymmAlgHom_apply]
  exact he

/-- The affine chart of a monic polynomial expressed through its roots,
with the coefficients in ascending order. -/
def chart (b : ℕ) : CoeffRing b →ₐ[ℂ] RootRing (Fin b) :=
  (elementary b).comp (dehomogenize.comp (descend b))

theorem chart_zero (p : CoeffRing b) (hp : p.IsHomogeneous d) (hz : chart b p = 0) : p = 0 := by
  have hs : dehomogenize (descend b p) = 0 := elementary_injective (by rw [map_zero]; exact hz)
  have he := eq_zero_of_dehomogenize_eq_zero _ (descend_homogeneous p hp) hs
  have h := congrArg (ascend b) he
  rw [map_zero,← AlgHom.comp_apply,ascend_descend,AlgHom.id_apply] at h
  exact h

theorem chart_X (i : Fin (b+1)) :
    chart b (X i) = (rootPolynomial (V:=Fin b)).coeff i.val := by
  have hi : i.val ≤ Fintype.card (Fin b) := by rw [Fintype.card_fin]; omega
  rw [rootPolynomial_coeff _ hi,Fintype.card_fin]
  have hv : b-i.val = i.rev.val := by rw [Fin.val_rev]; omega
  rw [hv]
  simp only [chart,AlgHom.comp_apply,descend,aeval_X,map_mul]
  generalize i.rev = k
  cases k using Fin.cases with
  | zero => simp [esymm]
  | succ k => simp [dehomogenize,elementary]

theorem chart_lift (p : RootRing (Fin b)) (hp : p.IsSymmetric)
    (hdeg : ∀ i, p.degreeOf i ≤ d) :
    ∃ q : CoeffRing b, q.IsHomogeneous d ∧ chart b q = p := by
  obtain ⟨u,hu,he⟩ := symmetric_esymm_degree p hp hdeg
  refine ⟨ascend b (homogeneousExtension d u),
    ascend_homogeneous _ (homogeneousExtension_isHomogeneous _ _),?_⟩
  unfold chart
  rw [AlgHom.comp_apply,AlgHom.comp_apply,← AlgHom.comp_apply (descend b),
    descend_ascend,AlgHom.id_apply,dehomogenize_homogeneousExtension _ hu]
  exact he

end
end Foulkes.MarkedBinary.RootResidues
