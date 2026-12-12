import Foulkes.FixedScale.LargeBox.Regular

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}

def normalized (α : Atom r d) (i : Fin (r+2)) := (α.val i.succ:ℝ) / z.span i

theorem normalized_nonneg (α : Atom r d) (i : Fin (r+2)) : 0 ≤ z.normalized α i :=
  div_nonneg (Nat.cast_nonneg _) (z.span_pos _).le

theorem normalized_le (α : Atom r d) (i : Fin (r+2)) :
    z.normalized α i ≤ z.distance α :=
  single_le_sum (f:=z.normalized α) (fun j _ => z.normalized_nonneg α j) (mem_univ i)

def marked (i : Fin (r+2)) (d : ℕ) := univ.filter (fun α : Atom r d => 1 ≤ α.val i.succ)

def remove (i : Fin (r+2)) (α : ↥(marked i d)) : Atom r d :=
  ColorMove.move i.succ 0 (Fin.succ_ne_zero i) 1 α.val (mem_filter.mp α.property).2

theorem remove_injective (i : Fin (r+2)) : Function.Injective (remove (d:=d) i) :=
  fun _ _ e => Subtype.ext (ColorMove.injective e)

theorem distance_remove (i : Fin (r+2)) (α : ↥(marked i d)) :
    z.distance α.val ≤ z.distance (remove i α)+1 := by
  have hj (j : Fin (r+2)) : z.normalized α.val j ≤
      z.normalized (remove i α) j + (if j=i then 1 else 0) := by
    by_cases h : j = i
    · subst j
      have hα : 1 ≤ α.val.val i.succ := (mem_filter.mp α.property).2
      simp only [normalized,remove,ColorMove.move,ite_true,Fin.succ_ne_zero,ite_false,add_zero,
        Nat.cast_sub hα,Nat.cast_one,sub_div]
      linarith only [(div_le_one (z.span_pos i)).mpr (z.span_ge i)]
    · simp [normalized,remove,ColorMove.move,h]
  have h := sum_le_sum (s:=univ) fun j _ => hj j
  rw [sum_add_distrib] at h
  simpa only [normalized,distance,sum_ite_eq',mem_univ,ite_true] using h

theorem remove_log (i : Fin (r+2)) (α : ↥(marked i d)) :
    affineColorLog α.val z.u z.v = affineColorLog (remove i α) z.u z.v + z.v i.succ := by
  rw [affineColorLog,affineColorLog,remove,ColorMove.sum_move,z.eqs.1]
  push_cast; ring

def markedBound (r : ℕ) (A : ℝ) := 2*A * exp (1/(8*A)) * momentBound r

/-- Reserving one occurrence before halving the box retains the small
probability of a sparse letter even in an exponentially tilted moment. -/
theorem marked_moment (h : z.Regular A) (i : Fin (r+2)) :
    ∑ α ∈ marked i d, exp (affineColorLog α z.u z.v + z.distance α/(8*A)) ≤
      markedBound r A * n * z.odds i := by
  let g := fun α : Atom r d => exp (affineColorLog α z.u z.v + z.distance α/(8*A))
  let K := 2*A*z.odds i * exp (1/(8*A))
  have hA := zero_lt_one.trans_le h.one
  have ho := z.odds_pos i
  have hk : 0 ≤ K := by unfold K; positivity
  have ht (α : ↥(marked i d)) : g α.val ≤ K * g (remove i α) := by
    unfold g K
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (z.space_upper h.one h.count i) (exp_pos _).le) (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp,z.remove_log]
    have hdist := div_le_div_of_nonneg_right (z.distance_remove i α) (by positivity : (0:ℝ) ≤ 8*A)
    rw [add_div] at hdist
    linarith only [hdist]
  have hs := sum_le_sum (s:=univ) fun α _ => ht α
  rw [sum_coe_sort (marked i d) g,← mul_sum,← sum_image (remove_injective i).injOn] at hs
  have hm := (sum_le_sum_of_subset_of_nonneg (f:=g) (subset_univ (univ.image (remove (d:=d) i)))
    (fun _ _ _ => (exp_pos _).le)).trans (z.moment h.one h.count)
  refine (hs.trans (mul_le_mul_of_nonneg_left hm hk)).trans_eq ?_
  unfold K markedBound
  ring

def powerBound (r p : ℕ) (A : ℝ) := ((16*A)^p * p.factorial) * markedBound r A

theorem power_point {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hA : 0 < A) (p : ℕ) :
    a^p ≤ (16*A)^p * p.factorial * exp (b/(16*A)) := by
  have he := pow_div_factorial_le_exp _ (div_nonneg (ha.trans hab) (by positivity : 0 ≤ 16*A)) p
  rw [div_pow,div_div] at he
  exact (pow_le_pow_left₀ ha hab p).trans (((div_le_iff₀ (by positivity)).mp he).trans_eq (by ring))

theorem marginal (h : z.Regular A) (i : Fin (r+2)) {p : ℕ} (hp : 0 < p) :
    ∑ α : Atom r d, z.normalized α i ^ p *
      exp (affineColorLog α z.u z.v + z.distance α/(16*A)) ≤
        powerBound r p A * n * z.odds i := by
  let f (α : Atom r d) := z.normalized α i ^ p *
      exp (affineColorLog α z.u z.v + z.distance α/(16*A))
  let K := (16*A)^p * p.factorial
  have hA := zero_lt_one.trans_le h.one
  have he : ∑ α, f α = ∑ α ∈ marked i d, f α := by
    symm
    apply sum_subset (subset_univ _)
    intro α _ hα
    have h₀ : α.val i.succ = 0 := by simp [marked] at hα; omega
    simp [f,normalized,h₀,zero_pow hp.ne']
  have ht (α : Atom r d) : f α ≤ K * exp (affineColorLog α z.u z.v + z.distance α/(8*A)) := by
    have hh := power_point (z.normalized_nonneg α i) (z.normalized_le α i) hA p
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
    rw [mul_assoc _ (exp _) (exp _),← exp_add]
    unfold K
    congr 2
    ring
  have hs := sum_le_sum (s:=marked i d) fun α _ => ht α
  rw [← mul_sum] at hs
  refine le_trans he.le ((hs.trans (mul_le_mul_of_nonneg_left (z.marked_moment h i)
    (by unfold K; positivity))).trans_eq ?_)
  unfold K powerBound
  ring

end
end Foulkes.FixedScale.LargeBox.Saddle
