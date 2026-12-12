import Foulkes.FixedScale.Spatial.Saddle
import Foulkes.FixedScale.Scales

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section

variable {k r d : ℕ} {u M R : ℝ} {w : Fin (r+2) → ℝ}

def sizeProduct (w : Fin k → ℝ) (t : ℝ) := ∏ i, max 1 (w i/t)

theorem sizeProduct_ge (w : Fin k → ℝ) (t : ℝ) : 1 ≤ sizeProduct w t :=
  one_le_prod₀ fun _ _ => le_max_left _ _

theorem sizeProduct_anti {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : sizeProduct w y ≤ sizeProduct w x :=
  prod_le_prod₀ (fun _ _ => zero_le_one.trans (le_max_left _ _)) fun i _ =>
    max_le_max_left _ (div_le_div_of_nonneg_left (hw i) hx hxy)

structure Scale (w : Fin k → ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  eq : R = sizeProduct w R

theorem scale_exists {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) : ∃ R, Scale w R := by
  let p := sizeProduct w 1
  have hp := sizeProduct_ge w 1
  have hc : ContinuousOn (sizeProduct w) (Set.Ioi 0) :=
    continuousOn_finsetProd _ fun i _ =>
      ContinuousOn.sup continuousOn_const (continuousOn_const.div continuousOn_id
        fun _ ht => ne_of_gt ht)
  have hh : ContinuousOn (fun t => t-sizeProduct w t) (Set.Icc 1 p) :=
    (continuousOn_id.sub hc).mono (fun _ ht => zero_lt_one.trans_le ht.1)
  obtain ⟨R,hR,he⟩ := intermediate_value_Icc hp hh (show (0:ℝ) ∈
      Set.Icc (1 - sizeProduct w 1) (p - sizeProduct w p) from
        ⟨sub_nonpos.mpr hp,sub_nonneg.mpr (sizeProduct_anti hw zero_lt_one hp)⟩)
  exact ⟨R,zero_lt_one.trans_le hR.1,sub_eq_zero.mp he⟩

theorem configuration_scale (x : Configuration r) :
    Scale (fun i => (x.rows i.succ:ℝ)) x.scale := ⟨x.scale_pos,x.scale_eq⟩

namespace Scale
variable {w : Fin k → ℝ}
theorem ge (h : Scale w R) : 1 ≤ R := (sizeProduct_ge w R).trans_eq h.eq.symm

theorem below {p : Fin k → ℝ} {Q : ℝ} (hp : Scale p Q) (hw : Scale w R)
    (h : ∀ i, p i ≤ w i) (hn : ∀ i, 0 ≤ w i) : Q ≤ R := by
  by_contra! he
  have hu : sizeProduct p Q ≤ sizeProduct w Q :=
    prod_le_prod₀ (fun _ _ => zero_le_one.trans (le_max_left _ _)) fun i _ =>
      max_le_max_left _ (div_le_div_of_nonneg_right (h i) hp.pos.le)
  exact he.not_ge (hp.eq.trans_le (hu.trans ((sizeProduct_anti hn hw.pos he.le).trans_eq hw.eq.symm)))

theorem square (h : Scale w R) (i : Fin k) : w i ≤ R^2 := by
  have he : max 1 (w i/R) ≤ R := by
    refine le_trans ?_ h.eq.symm.le
    rw [sizeProduct,← mul_prod_erase _ _ (mem_univ i)]
    exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _))
      (one_le_prod₀ fun _ _ => le_max_left _ _)
  rw [sq]
  exact (div_le_iff₀ h.pos).mp ((le_max_right _ _).trans he)
end Scale

namespace Saddle
variable (z : Saddle d w u)

theorem volume_pos : 0 < volume z.v := zero_lt_one.trans_le (volume_ge z.neg)

theorem scale_le (h : Scale w R) : R ≤ 2^(r+2)*volume z.v := by
  rcases le_total R (volume z.v) with hh|hh
  · exact hh.trans (le_mul_of_one_le_left z.volume_pos.le (one_le_pow₀ (by norm_num)))
  have he (i) : max 1 (w i/R) ≤ 2 * width z.v i := by
    have ha := sub_nonneg.mpr (width_ge z.neg i)
    apply max_le (by linarith only [width_ge z.neg i])
    rw [div_le_iff₀ h.pos]
    linarith only [z.upper i,h.pos,mul_le_mul_of_nonneg_left hh ha]
  refine h.eq.trans_le ?_
  simpa only [sizeProduct,volume,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (le_max_left _ _)) (fun i _ => he i)

def volumeConstant (r : ℕ) (M : ℝ) := (1+lowerConstant r M)^(r+2)

theorem lowerConstant_pos (r : ℕ) (M : ℝ) : 0 < lowerConstant r M := by
  unfold lowerConstant; positivity

theorem volume_le (h : Scale w R) (hw : 2^(r+3) < w 0) (hm : -M ≤ u) :
    volume z.v ≤ volumeConstant r M * R := by
  have ha := lowerConstant_pos r M
  rcases le_total (volume z.v) R with hh|hh
  · exact hh.trans (le_mul_of_one_le_left h.pos.le
      (one_le_pow₀ (le_add_of_nonneg_right ha.le)))
  have he (i) : width z.v i ≤ (1+lowerConstant r M) * max 1 (w i/R) := by
    have hl := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (width_ge z.neg i))
    have ht : width z.v i - 1 ≤ lowerConstant r M * (w i/R) := by
      rw [← mul_div_assoc,le_div_iff₀ h.pos]
      exact hl.trans (z.lower hw hm i)
    linarith only [ht,le_max_left (1:ℝ) (w i/R),
      mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (w i/R)) ha.le]
  have ht := prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge z.neg i))
    (fun i _ => he i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← sizeProduct,← h.eq] at ht
  exact ht

end Saddle
end
end Foulkes.FixedScale.Spatial
