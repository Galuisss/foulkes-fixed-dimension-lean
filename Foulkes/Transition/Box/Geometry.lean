import Foulkes.FixedScale.LargeBox.Loss

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
noncomputable section

abbrev Atom (r d : ℕ) := InnerWeights (r+3) d

/-- A finite box in the coordinates other than the first letter. The
first letter supplies the unused degree in each part. -/
structure Rectangle (r d : ℕ) where
  width : Fin (r+2) → ℕ
  width_pos : ∀ i, 0 < width i
  anchor : Fin (r+2)
  offset : ℕ
  offset_pos : 0 < offset
  room : 2*(offset+∑ i, width i) ≤ d

namespace Rectangle
variable {r d : ℕ} (B : Rectangle r d)

abbrev Grid := ∀ i, Fin (B.width i)

def translation (i : Fin (r+2)) (m : ℕ) : Fin (r+2) → ℕ :=
  fun j => if j=i then m else 0

theorem sum_translation (i : Fin (r+2)) (m : ℕ) :
    ∑ j, translation i m j = m := by
  simp [translation]

def coordinates (k : B.Grid) (i : Fin (r+2)) : ℕ :=
  (k i).val + translation B.anchor B.offset i

theorem coordinates_sum_le (k : B.Grid) :
    ∑ i, B.coordinates k i ≤ B.offset + ∑ i, B.width i := by
  unfold coordinates
  rw [sum_add_distrib,sum_translation,add_comm B.offset]
  gcongr with i _
  exact (k i).isLt.le

def complete (c : Fin (r+2) → ℕ) (hc : ∑ i, c i ≤ d) : Atom r d :=
  ⟨Fin.cons (d - ∑ i, c i) c, mem_piAntidiag.mpr
    ⟨by rw [Fin.sum_univ_succ,Fin.cons_zero]; simp only [Fin.cons_succ]; exact Nat.sub_add_cancel hc,
      by simp⟩⟩

@[simp] theorem complete_succ (c : Fin (r+2) → ℕ) (hc) (i : Fin (r+2)) :
    (complete (d:=d) c hc).val i.succ = c i := rfl

def base (k : B.Grid) : Atom r d :=
  complete (B.coordinates k) ((B.coordinates_sum_le k).trans (by have := B.room; omega))

def twice (k : B.Grid) : Atom r d :=
  complete (fun i => 2*B.coordinates k i) (by
    rw [← mul_sum]
    exact (Nat.mul_le_mul_left _ (B.coordinates_sum_le k)).trans B.room)

def shifted (i : Fin (r+2)) (j : ℕ) (hj : j ≤ B.width i) (k : B.Grid) : Atom r d :=
  complete (fun l => B.coordinates k l+translation i j l) (by
    rw [sum_add_distrib,sum_translation]
    have hsingle : B.width i ≤ ∑ l, B.width l :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hb := B.coordinates_sum_le k
    have hr := B.room
    omega)

@[simp] theorem base_succ (k : B.Grid) (i : Fin (r+2)) :
    (B.base k).val i.succ = B.coordinates k i := rfl

@[simp] theorem twice_succ (k : B.Grid) (i : Fin (r+2)) :
    (B.twice k).val i.succ = 2*B.coordinates k i := rfl

@[simp] theorem shifted_succ (i : Fin (r+2)) (j : ℕ) (hj : j ≤ B.width i)
    (k : B.Grid) (l : Fin (r+2)) :
    (B.shifted i j hj k).val l.succ = B.coordinates k l+translation i j l := rfl

theorem coordinates_injective : Function.Injective B.coordinates := by
  intro k k' he
  funext i
  apply Fin.ext
  exact Nat.add_right_cancel (congrFun he i)

theorem base_injective : Function.Injective B.base := by
  intro k k' h
  apply B.coordinates_injective
  funext i
  simpa only [base_succ] using congrArg (fun α : Atom r d => α.val i.succ) h

theorem twice_injective : Function.Injective B.twice := by
  intro k k' h
  apply B.coordinates_injective
  funext i
  have he := congrArg (fun α : Atom r d => α.val i.succ) h
  simp only [twice_succ] at he
  omega

theorem shifted_injective (i : Fin (r+2)) {j : ℕ} (hj : j ≤ B.width i) :
    Function.Injective (B.shifted i j hj) := by
  intro k k' h
  apply B.coordinates_injective
  funext l
  exact Nat.add_right_cancel (congrArg (fun α : Atom r d => α.val l.succ) h)

theorem base_anchor (k : B.Grid) : B.offset ≤ (B.base k).val B.anchor.succ := by
  simp [base_succ,coordinates,translation]

theorem twice_anchor (k : B.Grid) : B.offset ≤ (B.twice k).val B.anchor.succ := by
  have h := B.base_anchor k
  simp only [base_succ,twice_succ] at h ⊢
  omega

theorem shifted_anchor (i : Fin (r+2)) (j : ℕ) (hj : j ≤ B.width i) (k : B.Grid) :
    B.offset ≤ (B.shifted i j hj k).val B.anchor.succ :=
  (B.base_anchor k).trans (Nat.le_add_right _ _)

def Coverage (S : Finset (Atom r d)) : Prop :=
  (∀ k, B.base k ∈ S) ∧ (∀ k, B.twice k ∈ S) ∧
    ∀ (i : Fin (r+2)) (j : ℕ) (hj : j ≤ B.width i) (k : B.Grid), B.shifted i j hj k ∈ S

theorem coverage_of_anchor {S : Finset (Atom r d)}
    (h : ∀ α : Atom r d, B.offset ≤ α.val B.anchor.succ → α ∈ S) : B.Coverage S :=
  ⟨fun k => h _ (B.base_anchor k),fun k => h _ (B.twice_anchor k),
    fun i j hj k => h _ (B.shifted_anchor i j hj k)⟩

theorem affine_of_succ (α : Atom r d) (u : ℝ) (v : Fin (r+3) → ℝ) (hv : v 0 = 0) :
    affineColorLog α u v = u + ∑ i : Fin (r+2), (α.val i.succ:ℝ)*v i.succ := by
  rw [affineColorLog,Fin.sum_univ_succ,hv,mul_zero,zero_add]

theorem affine_twice (u : ℝ) (v : Fin (r+3) → ℝ) (hv : v 0 = 0) (k : B.Grid) :
    affineColorLog (B.twice k) u v = 2*affineColorLog (B.base k) u v-u := by
  simp only [affine_of_succ _ _ _ hv,base_succ,twice_succ,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,← mul_sum]
  ring

theorem affine_shifted (u : ℝ) (v : Fin (r+3) → ℝ) (hv : v 0 = 0)
    (i : Fin (r+2)) (j : ℕ) (hj : j ≤ B.width i) (k : B.Grid) :
    affineColorLog (B.shifted i j hj k) u v = affineColorLog (B.base k) u v+(j:ℝ)*v i.succ := by
  simp only [affine_of_succ _ _ _ hv,base_succ,shifted_succ,Nat.cast_add,add_mul,sum_add_distrib]
  unfold translation
  simp only [Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  ring

theorem card_grid : Fintype.card B.Grid = ∏ i, B.width i := by
  simp [Grid,Fintype.card_pi]

theorem card_grid_pos : 0 < Fintype.card B.Grid := by
  let k : B.Grid := fun i => ⟨0,B.width_pos i⟩
  exact Fintype.card_pos_iff.mpr ⟨k⟩

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
