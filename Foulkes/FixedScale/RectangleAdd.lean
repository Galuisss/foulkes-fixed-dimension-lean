import Foulkes.Highest.RectanglePositive
import Foulkes.Highest.Outer
import Foulkes.FixedScale.FarSequences
import Foulkes.FixedComparison

namespace Foulkes.FixedScale
open OAI.Problem346.FiniteCharacter OAI.Problem346.FiniteCharacter.Highest Foulkes.Finite
noncomputable section
variable {a r : ℕ}

def stripRows (r h a : ℕ) (i : Fin r) : ℕ := if i.val < h then 2*a else 0

theorem stripRows_sorted (r h a : ℕ) : Antitone (stripRows r h a) := by
  intro i j hij
  unfold stripRows
  split_ifs <;> omega

theorem stripRows_data {h : ℕ} (hh : h ≤ r) (a : ℕ) :
    (∑ i, stripRows r h a i) = h*2*a ∧
    schurMultiplicity (h*2) a (stripRows r h a) =
      schurMultiplicity (h*2) a (fun _ : Fin h => 2*a) := by
  induction r, hh using Nat.le_induction with
  | base =>
    have eq : stripRows h h a = fun _ => 2*a := funext fun i => by simp [stripRows]
    rw [eq]
    simp [mul_assoc]
  | succ r hr ih =>
    have hz : stripRows (r+1) h a (Fin.last r) = 0 := by simp [stripRows,not_lt.mpr hr]
    rw [Fin.sum_univ_castSucc,hz,add_zero,schur_drop_zero _ hz]
    exact ih

def Increment (a : ℕ) (s : Fin r → ℕ) : Prop :=
  Antitone s ∧ ∃ k : ℕ, ∑ i, s i = k*a ∧
    ∀ (n : ℕ) (l : Fin r → ℕ), Antitone l → ∑ i, l i = n*a →
      schurMultiplicity n a l ≤ schurMultiplicity (n+k) a (l+s)

theorem increment_zero : Increment (r:=r) a 0 :=
  ⟨fun _ _ _ => le_rfl,0,by simp,fun _ _ _ _ => by simp⟩

theorem Increment.add {s t : Fin r → ℕ} (hs : Increment a s) (ht : Increment a t) :
    Increment a (s+t) := by
  obtain ⟨hs,k,hk,H⟩ := hs
  obtain ⟨ht,j,hj,G⟩ := ht
  refine ⟨hs.add ht,k+j,by simp [Finset.sum_add_distrib,hk,hj,add_mul],?_⟩
  intro n l hl hx
  rw [← add_assoc,← add_assoc]
  exact (H _ _ hl hx).trans (G _ _ (hl.add hs) (by simp [Finset.sum_add_distrib,hx,hk,add_mul]))

theorem Increment.multiple {s : Fin r → ℕ} (hs : Increment a s) (k : ℕ) : Increment a (k • s) := by
  induction k with
  | zero => simpa using (increment_zero (a:=a) (r:=r))
  | succ k ih => rw [succ_nsmul]; exact ih.add hs

theorem increment_sum (f : ℕ → Fin r → ℕ) (s : Finset ℕ) (h : ∀ j ∈ s, Increment a (f j)) :
    Increment a (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact increment_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem gap_increment (cuts : ℕ → ℕ)
    (rect : ∀ h ≤ r, 0 < schurMultiplicity (h*2) a (fun _ : Fin h => 2*a)) :
    Increment a (fun i => (2*a)*rowsFromGaps r cuts i) := by
  have he : (fun i => (2*a)*rowsFromGaps r cuts i) =
      ∑ j ∈ Finset.range r, cuts j • stripRows r (j+1) a := by
    funext i
    rw [Finset.sum_apply,rowsFromGaps,Finset.mul_sum]
    have heq : Finset.Ico i.val r = (Finset.range r).filter (fun j => i.val < j+1) := by
      ext j; simp; omega
    rw [heq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp [stripRows,mul_ite,mul_comm]
  rw [he]
  apply increment_sum
  intro j hj
  apply Increment.multiple
  have h := Finset.mem_range.mp hj
  obtain ⟨hs,eq⟩ := stripRows_data (show j+1 ≤ r from h) a
  have hp := eq.symm ▸ rect (j+1) h
  exact ⟨stripRows_sorted ..,(j+1)*2,hs,fun _ _ hl sl =>
    schur_add hl (stripRows_sorted ..) sl hs hp⟩

theorem comparison_of_far_reduction (x y : Configuration r)
    (rect : ∀ h ≤ r+3, 0 < schurMultiplicity (h*2) x.a (fun _ : Fin h => 2*x.a))
    (h : FarShapeReduction 2 x y) : y.targetMultiplicity ≤ x.targetMultiplicity := by
  obtain ⟨ha,h⟩ := h
  have sy : ∑ i, y.rows i = y.b*x.a := y.size.trans (by rw [ha,mul_comm])
  have sx := x.size.trans (Nat.mul_comm _ _)
  have hpos : 0 < x.a := by have := x.a_ge_two; omega
  unfold Configuration.targetMultiplicity
  rw [ha]
  apply Int.cast_le.mpr
  rcases h with ⟨h₀,ht⟩|⟨cuts,hc⟩
  · apply schur_outer y.rows x.rows y.sorted sy sx ht
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [← sy, ← sx, Fin.sum_univ_succ y.rows, Fin.sum_univ_succ x.rows]
    simp_rw [ht]
    omega
  · obtain ⟨_,k,hs,hk⟩ := gap_increment cuts rect
    have he : x.rows = y.rows + (fun i => (2*x.a)*rowsFromGaps (r+3) cuts i) := funext hc
    have hb : x.b = y.b+k := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [← sx, he]
      simp only [Pi.add_apply,Finset.sum_add_distrib,sy,hs,add_mul]
    rw [hb,he]
    exact hk _ _ y.sorted sy

theorem far_shape_monotonicity (r : ℕ) :
    FarShapeMonotonicity (r:=r) Configuration.targetMultiplicity 2 := by
  refine ⟨2^(r+3),fun x y hx h => comparison_of_far_reduction x y (fun j hj => ?_) h⟩
  apply schurMultiplicity_rectangle_pos
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans hx

end
end Foulkes.FixedScale
