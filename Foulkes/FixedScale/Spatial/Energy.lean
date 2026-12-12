import Foulkes.FixedScale.Spatial.Count

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {k d : ℕ} {v z w : Fin k → ℝ} {u t : ℝ}

theorem density_lt {a b : ℝ} (hab : a < b) (hb : b < 0) :
    binaryDensity a < binaryDensity b := by
  rw [binaryDensity,binaryDensity,div_lt_div_iff₀
    (sub_pos.mpr (exp_lt_one_iff.mpr (hab.trans hb))) (sub_pos.mpr (exp_lt_one_iff.mpr hb))]
  linarith only [exp_lt_exp.mpr hab]

def divergence (a b : ℝ) := (a-b)*(binaryDensity a-binaryDensity b)

theorem divergence_pos {a b : ℝ} (ha : a < 0) (hb : b < 0) (h : a ≠ b) :
    0 < divergence a b := by
  rcases lt_or_gt_of_ne h with hh|hh
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hh) (sub_neg.mpr (density_lt hh hb))
  exact mul_pos (sub_pos.mpr hh) (sub_pos.mpr (density_lt hh ha))

theorem divergence_nonneg {a b : ℝ} (ha : a < 0) (hb : b < 0) : 0 ≤ divergence a b := by
  by_cases h : a=b
  · simp [divergence,h]
  exact (divergence_pos ha hb h).le

def energy (S : Finset (Atom k d)) (u : ℝ) (v : Fin k → ℝ) (t : ℝ) (z : Fin k → ℝ) :=
  ∑ α ∈ S, divergence (logAt α u v) (logAt α t z)

theorem energy_eq (S : Finset (Atom k d)) (u : ℝ) (v : Fin k → ℝ) (t : ℝ) (z : Fin k → ℝ) :
    energy S u v t z = (u-t)*(mean S u v-mean S t z) +
      ∑ i,(v i-z i)*(load S u v i-load S t z i) := by
  simp only [load,mean,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s:=univ) (t:=S),← sum_add_distrib]
  apply sum_congr rfl
  intro α _
  have ht : logAt α u v - logAt α t z = u-t + ∑ i,(v i-z i)*(part α i:ℝ) := by
    simp only [logAt,sub_mul,sum_sub_distrib,mul_comm (v _) (part α _:ℝ),
      mul_comm (z _) (part α _:ℝ)];ring
  rw [divergence,ht,add_mul,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem energy_nonneg {S : Finset (Atom k d)} (hs : NonemptyParts S) (hu : u ≤ 0)
    (hv : ∀ i, v i < 0) (ht : t ≤ 0) (hz : ∀ i, z i < 0) :
    0 ≤ energy S u v t z :=
  sum_nonneg fun _ ha => divergence_nonneg (logAt_neg hu hv (hs _ ha)) (logAt_neg ht hz (hs _ ha))

def axis (d : ℕ) (i : Fin k) := pureColor d i.succ

theorem axis_part (i : Fin k) :
    part (axis d i) = fun j => if j=i then d else 0 := by
  funext j;simp [part,axis,pureColor]

theorem axis_mem (hd : 2 ≤ d) (i : Fin k) : axis d i ∈ parts k d 2 := by
  simp [parts,axis_part,hd]

theorem axis_log (i : Fin k) : logAt (axis d i) u v = u+d*v i := by
  simp [logAt,axis_part,ite_mul]

theorem load_injective (hd : 2 ≤ d) (hu : u ≤ 0)
    (hv : ∀ i, v i < 0) (hz : ∀ i, z i < 0)
    (he : load (parts k d 2) u v = load (parts k d 2) u z) : v = z := by
  funext i
  by_contra h
  have hc : logAt (axis d i) u v ≠ logAt (axis d i) u z := by
    rw [axis_log,axis_log]
    exact fun heq => h (mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0) (add_left_cancel heq))
  have hh (α) (hα : α ∈ parts k d 2) :=
    And.intro (logAt_neg hu hv (nonsingleton _ _ α hα)) (logAt_neg hu hz (nonsingleton _ _ α hα))
  have ha := hh _ (axis_mem hd i)
  have hp : 0 < energy (parts k d 2) u v u z :=
    sum_pos' (fun α hα => divergence_nonneg (hh α hα).1 (hh α hα).2)
      ⟨_,axis_mem hd i,divergence_pos ha.1 ha.2 hc⟩
  simp [energy_eq,he] at hp

theorem mean_increasing {S : Finset (Atom k d)} (hs : NonemptyParts S) (hut : u < t) (ht : t ≤ 0)
    (hv : ∀ i, v i < 0) (hz : ∀ i, z i < 0) (he : load S u v = load S t z) :
    mean S u v ≤ mean S t z := by
  have hp := energy_nonneg hs (hut.le.trans ht) hv ht hz
  simp only [energy_eq,he,sub_self,mul_zero,sum_const_zero,add_zero] at hp
  by_contra! h
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr hut) (sub_pos.mpr h)).not_ge hp

end
end Foulkes.FixedScale.Spatial
