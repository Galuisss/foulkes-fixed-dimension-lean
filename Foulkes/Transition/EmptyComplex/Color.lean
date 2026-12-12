import Foulkes.Transition.EmptyComplex.Axis
import Foulkes.Transition.EmptyComplex.Disk
import Foulkes.Transition.ActiveReal.Singletons
import Foulkes.Transition.EmptyCountPole
import Foulkes.Transition.CountProfile

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Finset Real Spatial
open scoped BigOperators Classical
noncomputable section

variable {r : ℕ}

/-- Uniform positive-color mean bound on the enlarged logarithmic chart. -/
def meanMajorant (w : Fin (r+2) → ℝ) : ℝ :=
  (4:ℝ)^(r+3)*(r+2)*width w (Fin.succ 0)*volume w

private theorem width_quarter_le {w : Fin (r+2) → ℝ} {i : Fin (r+2)} (hw : w i < 0) :
    width (fun j => w j/4) i ≤ 4*width w i := by
  let q := exp (w i/4)
  have hq₀ : 0 < q := exp_pos _
  have hq : q < 1 := exp_lt_one_iff.mpr (by linarith only [hw])
  have he : exp (w i) = q^4 := by
    change exp (w i) = exp (w i/4)^4
    rw [← exp_nat_mul]
    norm_num
    ring
  have hd : 1-q^4 ≤ 4*(1-q) := by
    calc
      _ = (1+q+q^2+q^3)*(1-q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith only [hq.le,pow_le_one₀ hq₀.le hq.le (n:=2),pow_le_one₀ hq₀.le hq.le (n:=3)])
        (sub_nonneg.mpr hq.le)
  change (1-q)⁻¹ ≤ 4*(1-exp (w i))⁻¹
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (sub_pos.mpr hq)
    (sub_pos.mpr (exp_lt_one_iff.mpr hw)),one_mul,he]
  exact hd

/-- A fraction of the first positive-color slack absorbs the complex tilt. -/
theorem colorArgument_re_le {w : Fin (r+2) → ℝ} (hw : ∀ i, w i < 0) (hord : Antitone w)
    {p : Fin (r+2) → ℂ} (hp : ∀ i, (p i).re ≤ w i/2) {ξ : ℂ}
    (hξ : ‖ξ‖ ≤ slack w (Fin.succ 0)/4) {d : ℕ} (i : PositiveAlphabet r d) :
    (ξ+complexColorLog p i).re ≤ positiveSpatialLog i (fun j => w j/4) := by
  let W (j : Fin (r+2)) := w j/4
  have hW (j : Fin (r+2)) : W j < 0 := by dsimp [W]; linarith only [hw j]
  have hW' : Antitone W := fun _ _ hj => div_le_div_of_nonneg_right (hord hj) (by norm_num)
  have hcolor := positiveWeight_le_firstColor W hW hW' (ξ:=0) le_rfl i
  rw [exp_zero,one_mul,← exp_positiveSpatialLog,exp_le_exp] at hcolor
  have hξ' : ξ.re ≤ -W (Fin.succ 0) := by
    have he := (Complex.re_le_norm ξ).trans hξ
    change ξ.re ≤ -(w (Fin.succ 0)/4)
    linarith only [he,slack_le_neg w (Fin.succ 0)]
  have hlog : positiveSpatialLog i (fun j => (p j).re) ≤ 2*positiveSpatialLog i W := by
    simp only [positiveSpatialLog_apply,mul_sum]
    apply sum_le_sum
    intro j _
    have hj := mul_le_mul_of_nonneg_left (hp j) (Nat.cast_nonneg (i.val.2.val j))
    dsimp [W]
    linarith only [hj]
  rw [Complex.add_re,colorLog_re]
  linarith only [hξ',hlog,hcolor]

theorem colorArgument_re_neg {w : Fin (r+2) → ℝ} (hw : ∀ i, w i < 0) (hord : Antitone w)
    {p : Fin (r+2) → ℂ} (hp : ∀ i, (p i).re ≤ w i/2) {ξ : ℂ}
    (hξ : ‖ξ‖ ≤ slack w (Fin.succ 0)/4) {d : ℕ} (i : PositiveAlphabet r d) :
    (ξ+complexColorLog p i).re < 0 :=
  (colorArgument_re_le hw hord hp hξ i).trans_lt
    (positiveSpatialLog_neg _ (fun j => div_neg_of_neg_of_pos (hw j) (by norm_num)) i)

theorem norm_mean_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {w : Fin (r+2) → ℝ} (hw : ∀ i, w i < 0) (hord : Antitone w)
    {p : Fin (r+2) → ℂ} (hp : ∀ i, (p i).re ≤ w i/2) {ξ : ℂ}
    (hξ : ‖ξ‖ ≤ slack w (Fin.succ 0)/4) : ‖mean a b t p ξ‖ ≤ meanMajorant w := by
  let W (i : Fin (r+2)) := w i/4
  have hW (i : Fin (r+2)) : W i < 0 := by dsimp [W]; linarith only [hw i]
  have hW' : Antitone W := fun _ _ hi => div_le_div_of_nonneg_right (hord hi) (by norm_num)
  have hvol : volume W ≤ (4:ℝ)^(r+2)*volume w := by
    unfold volume
    have he := prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge hW i))
      (fun i _ => width_quarter_le (hw i))
    simpa only [W,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using he
  have hw₁ := width_quarter_le (hw (Fin.succ 0))
  change width W (Fin.succ 0) ≤ _ at hw₁
  have hsum {d : ℕ} (hd : 1 ≤ d) :
      ‖∑ i : PositiveAlphabet r d, Complex.exp (ξ+complexColorLog p i) /
        (1-Complex.exp (ξ+complexColorLog p i))‖ ≤ meanMajorant w := by
    let q (i : PositiveAlphabet r d) := exp (positiveSpatialLog i W)
    have hql (i : PositiveAlphabet r d) : q i < 1 := exp_lt_one_iff.mpr (positiveSpatialLog_neg W hW i)
    have hq (i : PositiveAlphabet r d) : ‖Complex.exp (ξ+complexColorLog p i)‖ ≤ q i := by
      rw [Complex.norm_exp]
      exact exp_le_exp.mpr (colorArgument_re_le hw hord hp hξ i)
    have hsum' : ∑ i : PositiveAlphabet r d, q i/(1-q i) =
        positiveCountMean d (fun j => exp (W j)) 0 := by
      simp only [q,positiveCountMean,exp_positiveSpatialLog,exp_zero,one_mul]
    have hM := ActiveReal.positiveMean_le d (u:=0) le_rfl hW hW'
    have hS := ActiveReal.singletonMean_le (u:=0) le_rfl hW hW'
    have hWv := volume_ge hW
    calc
      _ ≤ ∑ i : PositiveAlphabet r d, q i/(1-q i) :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_geometricMean_le (hql i) (hq i))
      _ = _ := hsum'
      _ ≤ (r+2:ℝ)*width W (Fin.succ 0)*volume W := by
        rw [ActiveReal.positiveCountMean_eq_positiveMean_add_singletons hd]
        let L := width W (Fin.succ 0)
        have hL : 0 ≤ L := zero_le_one.trans (width_ge hW _)
        have hL' : (r+1:ℝ)*(L-1) ≤ (r+1:ℝ)*L*volume W :=
          (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)).trans
            (le_mul_of_one_le_right (mul_nonneg (by positivity) hL) hWv)
        refine (add_le_add hM (hS.trans hL')).trans_eq ?_
        change L*volume W+(r+1:ℝ)*L*volume W = (r+2:ℝ)*L*volume W
        ring
      _ ≤ (r+2:ℝ)*(4*width w (Fin.succ 0))*((4:ℝ)^(r+2)*volume w) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hw₁ (by positivity)) hvol
          (zero_le_one.trans hWv) (mul_nonneg (by positivity)
            (mul_nonneg (by norm_num) (zero_le_one.trans (width_ge hw _))))
      _ = meanMajorant w := by rw [meanMajorant,pow_succ (4:ℝ) (r+2)]; ring
  rw [mean_eq_sum]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hsum ha) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (hsum hb) ht)).trans_eq (by ring)

end
end Foulkes.FixedScale.Transition.EmptyComplex
