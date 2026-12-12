import Foulkes.FixedScale.LargeBox.GapIdentity

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real ColorMove
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    {A : ℝ} {i j : Fin (r+3)}

def length (_ : Saddle x n d) (i : Fin (r+3)) := 1+weight x i/n
theorem length_ge (i) : 1 ≤ z.length i :=
  le_add_of_nonneg_right (div_nonneg (weight_pos _ _).le z.n_pos.le)
theorem length_pos (i) : 0 < z.length i := zero_lt_one.trans_le (z.length_ge _)

theorem edge_basic (hij : i < j) (α : Atom r d) :
    occ i j α * binaryDensity (affineColorLog α z.u z.v) ≤ z.edgeTerm i j α := by
  refine mul_le_mul_of_nonneg_left (le_div_self ?_ (z.edge_denom hij α)
    (sub_le_self _ (mul_nonneg (exp_pos _).le (exp_pos _).le))) (occ_nonneg _)
  exact Color.density_nonneg (z.eqs.2.1 _)

theorem edge_ge_load (hij : i < j) : weight x i ≤ z.edgeSum i j := by
  rw [← z.eqs.2.2 i,edgeSum]
  apply sum_le_sum
  intro α _
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (Color.density_nonneg (z.eqs.2.1 _))) (z.edge_basic hij α)

theorem pack_half (k : z.Index) : (d:ℝ)/2 ≤ ((z.pack k).val 0:ℝ) := by
  have hz := z.size
  rw [Fin.sum_univ_succ] at hz
  have hn := z.n_pos
  have hu : ((∑ i, (k i).val:ℕ):ℝ) ≤ (d:ℝ)/2 := by
    rw [Nat.cast_sum]
    refine (sum_le_sum (s:=univ) (fun i _ => z.index_bound k i)).trans ?_
    rw [← sum_div,div_le_iff₀ (by positivity)]
    linarith only [hz,weight_pos x 0]
  change (d:ℝ)/2 ≤ ((d-∑ i, (k i).val:ℕ):ℝ)
  rw [Nat.cast_sub (z.sum_bound k)]
  linarith only [hu]

def low (i : Fin (r+3)) (k : z.Index) : ℝ :=
  (Fin.cons ((d:ℝ)/2) (fun j : Fin (r+2) => ((k j).val:ℝ)) : Fin (r+3) → ℝ) i

theorem low_nonneg (i) (k : z.Index) : 0 ≤ z.low i k := by
  cases i using Fin.cases <;> simp only [low,Fin.cons_zero,Fin.cons_succ] <;> positivity

theorem low_le (i) (k : z.Index) : z.low i k ≤ ((z.pack k).val i:ℝ) := by
  cases i using Fin.cases with
  | zero => exact z.pack_half k
  | succ j => exact le_rfl

def reflect (j : Fin (r+2)) : Equiv.Perm z.Index :=
  Equiv.piCongrRight fun i => if i=j then Fin.revPerm else Equiv.refl _

theorem reflect_self (j : Fin (r+2)) (k : z.Index) :
    ((z.reflect j k j).val:ℝ) + (k j).val = z.cap j := by
  have he : (z.reflect j k j) = (k j).rev := by simp [reflect]
  rw [he]
  exact_mod_cast (show (k j).rev.val + (k j).val = z.cap j by rw [Fin.val_rev]; omega)

theorem low_reflect {j : Fin (r+2)} (hij : i < j.succ) (k : z.Index) :
    z.low i (z.reflect j k) = z.low i k := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have hne := (Fin.succ_lt_succ_iff.mp hij).ne
    simp [low,reflect,hne]

theorem low_sum (i) (hi : (2:ℝ)*n ≤ weight x i) :
    (Fintype.card z.Index:ℝ)*(weight x i/(8*n)) ≤ ∑ k, z.low i k := by
  have hn := z.n_pos
  cases i using Fin.cases with
  | zero =>
    have h : weight x 0 ≤ (d:ℝ)*n :=
      (single_le_sum (f:=weight x) (fun _ _ => (weight_pos _ _).le)
        (mem_univ _)).trans_eq z.size
    simp only [low,Fin.cons_zero,sum_const,card_univ,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    linarith only [h,weight_pos x 0]
  | succ i =>
    have hs := sum_congr (s₁:=univ) rfl (fun k _ => z.reflect_self i k)
    rw [sum_add_distrib,Equiv.sum_comp (z.reflect i) (fun k => ((k i).val:ℝ)),
      sum_const,card_univ,nsmul_eq_mul] at hs
    have hcap : 1 ≤ z.cap i := Nat.le_floor (by
      rw [Nat.cast_one,le_div_iff₀ (by positivity),one_mul]
      exact hi)
    have hc : (1:ℝ) ≤ z.cap i := by exact_mod_cast hcap
    have h₁ : weight x i.succ/(2*n) < (z.cap i:ℝ)+1 := Nat.lt_floor_add_one _
    have h₂ : weight x i.succ/(8*n) ≤ (z.cap i:ℝ)/2 := by
      rw [show weight x i.succ/(8*n) = weight x i.succ/(2*n)/4 by ring]
      linarith
    simp only [low,Fin.cons_succ]
    linarith only [hs,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Fintype.card z.Index))]

theorem joint_low {j : Fin (r+2)} (hij : i < j.succ) :
    (∑ k, z.low i k) * (z.length j.succ/4) ≤
    ∑ k, z.low i k * ((k j).val+1:ℝ) := by
  let f (k : z.Index) := z.low i k * ((k j).val+1:ℝ)
  have hk (k : z.Index) :
      z.low i k * (z.length j.succ / 2) ≤ f (z.reflect j k) + f k := by
    unfold f
    rw [z.low_reflect hij,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (z.low_nonneg _ _)
    have hh : weight x j.succ/(2*n) < (z.cap j:ℝ)+1 := Nat.lt_floor_add_one _
    rw [show weight x j.succ/(2*n) = (z.length j.succ-1)/2 by unfold length; ring] at hh
    linarith only [hh,z.reflect_self j k]
  have hsum := sum_le_sum (s:=univ) fun k _ => hk k
  rw [← sum_mul,sum_add_distrib,Equiv.sum_comp] at hsum
  change _ ≤ ∑ k, f k
  linarith only [hsum]

theorem pack_edge {j : Fin (r+2)} (hij : i < j.succ) :
    (∑ k, z.low i k*((k j).val+1:ℝ)) * z.floorMass ≤ z.edgeSum i j.succ := by
  have ht (k : z.Index) :
      z.low i k*((k j).val+1:ℝ)*z.floorMass ≤ z.edgeTerm i j.succ (z.pack k) := by
    refine le_trans ?_ (z.edge_basic hij _)
    have h₁ : z.low i k*((k j).val+1:ℝ) ≤ occ i j.succ (z.pack k) := by
      rw [occ,z.pack_succ]
      exact mul_le_mul_of_nonneg_right (z.low_le _ _) (by positivity)
    exact mul_le_mul h₁ ((z.pack_floor k).trans
      (le_div_self (exp_pos _).le (sub_pos.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 _)))
        (sub_le_self _ (exp_pos _).le))) z.floorMass_pos.le (occ_nonneg _)
  have hs := sum_le_sum (s:=univ) fun k _ => ht k
  rw [← sum_mul,← sum_image z.pack_injective.injOn] at hs
  exact hs.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun α _ _ => (mul_nonneg (occ_nonneg _) (Color.density_nonneg (z.eqs.2.1 α))).trans
      (z.edge_basic hij α))

theorem edge_lower (h : z.Regular A) (hij : i < j) :
    weight x i*z.length j ≤ 32*A*z.edgeSum i j := by
  have hp := zero_lt_one.trans_le h.one
  have hw := weight_pos x i
  have hj := z.length_pos j
  have hn := z.n_pos
  rcases le_or_gt (2*(n:ℝ)) (weight x i) with hi|hi
  · cases j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le i) hij)
    | succ j =>
      have hm := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (z.low_sum i hi)
        (div_nonneg hj.le (by norm_num))).trans (z.joint_low hij)) z.floorMass_pos.le).trans
        (z.pack_edge hij)
      have hc : weight x i*z.length j.succ*z.block ≤ 32*n*z.edgeSum i j.succ := by
        unfold block
        field_simp at hm
        linarith only [hm]
      apply le_of_mul_le_mul_left _ hn
      linarith only [mul_le_mul_of_nonneg_left h.count (mul_nonneg hw.le hj.le),
        mul_le_mul_of_nonneg_left hc hp.le]
  · have he : z.length j ≤ 3 := by
      have hl : weight x j/n ≤ 2 :=
        (div_le_iff₀ hn).mpr (((weight_sorted x) hij.le).trans hi.le)
      unfold length; linarith
    exact le_trans (mul_le_mul (z.edge_ge_load hij) (by linarith [h.one])
      hj.le (hw.le.trans (z.edge_ge_load hij))) (mul_comm _ _).le

end
end Foulkes.FixedScale.LargeBox.Saddle
