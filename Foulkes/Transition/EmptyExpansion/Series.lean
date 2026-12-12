import Foulkes.Transition.EmptyExpansion.Polynomial
import Foulkes.Transition.EmptyTaylor.Axis
import Foulkes.Transition.EmptyMoments.Real
import Foulkes.Transition.EmptySign.PhaseBase
import Foulkes.Transition.EmptyTails.Majorant

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}
open EmptyCenter EmptyMoments EmptyTaylor EmptySign
variable (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ)

def color (n : ℕ) :=
  iteratedDeriv n (fun w => Complex.exp (center q t s ξ p w)) 0
def extra (n : ℕ) :=
  iteratedDeriv n (fun w => Complex.exp (center q t s ξ p w)*shell q (ξ+w) p) 0

def correction (k : ℕ) :=
  higher k (insertionMultiplier q (p 0) s ξ t) (color q t s ξ p) -
    higher k (multiplier q (p 0) s ξ t) (extra q t s ξ p)

def inserted (k : ℕ) := complexInsertion q.a q.b p s ξ + correction q t s ξ p k

theorem pair_inserted (k : ℕ) :
    pair k (insertionMultiplier q (p 0) s ξ t) (color q t s ξ p) -
      pair k (multiplier q (p 0) s ξ t) (extra q t s ξ p) =
      inserted q t s ξ p k := by
  have hc : color q t s ξ p 0 = 1 := by simp [color,center]
  have he : extra q t s ξ p 0 = shell q ξ p := by simp [extra,center]
  have hm : multiplier q (p 0) s ξ t 0 = 1 := by simp [multiplier]
  rw [pair_eq,pair_eq,hc,he,insertionMultiplier,hm,mul_one,one_mul,one_mul,add_zero,
    inserted,correction]
  change _ = (axisDifference q (p 0) s - shell q ξ p)+_
  ring

section RealPoint
variable (s ξ : ℝ)

theorem full_color {R : ℝ} (hR : 0 < R)
    (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R) (m : ℕ) :
    moment s (emptyCountColorTerm q t (radii p) ξ) m =
      Complex.exp (pressure q t ξ p)*color q t s ξ p m := by
  rw [color,iteratedDeriv_center_eq_tsum q t s _ _ hR ha hb,← mul_assoc,← Complex.exp_add,
    add_neg_cancel,Complex.exp_zero,one_mul]
  simp only [moment,emptyCountColorTerm,Complex.ofReal_exp]
  exact tsum_congr fun _ => mul_comm _ _

theorem full_extra {R : ℝ} (hR : 0 < R)
    (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R) (m : ℕ) :
    moment s (emptyCountColorDerivativeTerm q t (radii p) ξ) m =
      Complex.exp (pressure q t ξ p)*extra q t s ξ p m := by
  rw [extra,iteratedDeriv_center_shell_eq_tsum q t s _ _ hR ha hb,← mul_assoc,← Complex.exp_add,
    add_neg_cancel,Complex.exp_zero,one_mul]
  simp only [moment,emptyCountColorDerivativeTerm,Complex.ofReal_exp]
  exact tsum_congr fun _ => mul_comm _ _

theorem full_series {R : ℝ} (hR : 0 < R)
    (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R) (k : ℕ) :
    pair k (insertionMultiplier q (p 0) s ξ t)
        (moment s (emptyCountColorTerm q t (radii p) ξ)) -
      pair k (multiplier q (p 0) s ξ t)
        (moment s (emptyCountColorDerivativeTerm q t (radii p) ξ)) =
      Complex.exp (pressure q t ξ p)*inserted q t s ξ p k := by
  rw [pair_factor k (full_color _ _ _ _ _ hR ha hb),pair_factor k (full_extra _ _ _ _ _ hR ha hb),
    ← mul_sub,pair_inserted]

theorem multiplier_real (w : ℂ) :
    multiplier q (p 0) s ξ t w = centeredAxisMultiplier q (p 0) t s ξ w := by
  simp only [multiplier,axisPressure,centeredAxisMultiplier,complexMixedAxisPressure,
    axisLogComplex,axisNumeratorAt,Complex.ofReal_zero,sub_zero,sub_add_eq_sub_sub]

theorem inserted_at_nat (j : ℕ) (hj : j ≤ q.a) :
    -(axisMixInsertionValue q j t (radii p 0)*MvPolynomial.eval₂Hom Complex.ofRealHom
        (radii p) (mixedColorCoeff q j t)+axisMixValue q j t (radii p 0)*
        MvPolynomial.eval₂Hom Complex.ofRealHom (radii p) (mixedColorDerivative q j t)) =
      Complex.exp (axisPressure q (p 0) s t-(s:ℂ)*ξ)*
        (insertionMultiplier q (p 0) s ξ t ((j:ℂ)-s)*emptyCountColorTerm q t (radii p) ξ j-
          multiplier q (p 0) s ξ t ((j:ℂ)-s)*emptyCountColorDerivativeTerm q t (radii p) ξ j) := by
  rw [negative_mixedInsertion_eq_centered q (p 0) (radii p) rfl t s ξ j hj (hj.trans q.a_le_b)]
  rw [insertionMultiplier,multiplier_real]
  simp only [axisPressure,axisDifference,complexMixedAxisPressure,axisLogComplex,axisNumeratorAt,
    Complex.ofReal_zero,sub_zero,sub_add_eq_sub_sub,emptyCountColorTerm,emptyCountColorDerivativeTerm]

def windowSum (S : Finset ℕ) :=
  -(∑ j ∈ S,
    (axisMixInsertionValue q j t (radii p 0)*MvPolynomial.eval₂Hom Complex.ofRealHom
        (radii p) (mixedColorCoeff q j t)+axisMixValue q j t (radii p 0)*
        MvPolynomial.eval₂Hom Complex.ofRealHom (radii p) (mixedColorDerivative q j t)))

theorem window_eq (S : Finset ℕ) (hs : ∀ j ∈ S,j ≤ q.a) :
    windowSum q t p S =
      Complex.exp (axisPressure q (p 0) s t-(s:ℂ)*ξ)*
        ((∑ j ∈ S,insertionMultiplier q (p 0) s ξ t ((j:ℂ)-s)*emptyCountColorTerm q t (radii p) ξ j) -
          ∑ j ∈ S,multiplier q (p 0) s ξ t ((j:ℂ)-s)*emptyCountColorDerivativeTerm q t (radii p) ξ j) := by
  rw [windowSum,← sum_neg_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun j hj => inserted_at_nat q t p s ξ j (hs j hj)

end RealPoint
end
end Foulkes.FixedScale.Transition.EmptyExpansion
