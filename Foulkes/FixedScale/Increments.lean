import Foulkes.FixedComparison

namespace Foulkes.FixedScale.Configuration
open OAI.Problem346.FiniteCharacter Foulkes.TailStability Finset Filter Topology
noncomputable section
variable {r : ℕ} (x : Configuration r)

abbrev second : ℕ := x.rows (Fin.succ (0 : Fin (r+2)))
def tailSize : ℕ := ∑ i : Fin (r+2), x.rows i.succ
def Legal : Prop := x.tailSize + x.second ≤ x.a^2

def trimmed (n d : ℕ) : Shape r := Fin.cons (n*d-x.tailSize) (fun i => x.rows i.succ)
@[simp] theorem trimmed_succ (n d : ℕ) (i : Fin (r+2)) :
    x.trimmed n d i.succ = x.rows i.succ := Fin.cons_succ _ _ _

theorem trimmed_eq {n d : ℕ} (h : n*d=x.a*x.b) : x.trimmed n d = x.rows := by
  have hs := x.size
  rw [Fin.sum_univ_succ] at hs
  funext i
  cases i using Fin.cases with
  | zero => change n*d - (∑ i : Fin (r+2), x.rows i.succ) = x.rows 0; omega
  | succ i => exact x.trimmed_succ _ _ _

theorem le_second (i : Fin (r+2)) : x.rows i.succ ≤ x.second :=
  x.sorted (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))

theorem legal_eventually {s : CaseSequence r}
    (hm : Tendsto (fun n => (s n).m / ((s n).a:ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (s n).Legal := by
  have ht := (hm.const_mul ((r:ℝ)+3))
  rw [mul_zero] at ht
  filter_upwards [(tendsto_order.mp ht).2 1 zero_lt_one] with n hn
  let x := s n
  have h : (r+3)*x.second ≤ x.a^2 := by
    rw [← mul_div_assoc] at hn
    have h' := (div_lt_iff₀ (pow_pos x.a_pos 2)).mp hn
    rw [one_mul] at h'
    exact_mod_cast h'.le
  have ht' : x.tailSize ≤ (r+2)*x.second := by
    simpa [tailSize] using (sum_le_sum (s:=univ) (fun i _ => x.le_second i))
  change x.tailSize + x.second ≤ x.a^2
  rw [show r+3=r+2+1 by omega, add_mul,one_mul] at h
  exact (Nat.add_le_add_right ht' _).trans h

theorem trimmed_data (hx : x.Legal) {n d : ℕ} (hn : x.a ≤ n) (hd : x.a ≤ d) :
    Antitone (x.trimmed n d) ∧ ∑ i, x.trimmed n d i = n*d := by
  have h := le_trans (show x.tailSize + x.second ≤ x.a*x.a by simpa [Legal,pow_two] using hx)
    (Nat.mul_le_mul hn hd)
  constructor
  · intro i j hij
    cases j using Fin.cases with
    | zero => rw [show i = 0 from le_antisymm hij (Fin.zero_le _)]
    | succ j =>
      rw [trimmed_succ]
      cases i using Fin.cases with
      | zero => exact (x.le_second j).trans (show x.second ≤ n*d-x.tailSize by omega)
      | succ i => rw [trimmed_succ]; exact x.sorted hij
  · rw [Fin.sum_univ_succ]
    simp_rw [trimmed_succ]
    exact Nat.sub_add_cancel (show x.tailSize ≤ n*d by omega)

def M (n d : ℕ) : ℝ := schurMultiplicity n d (x.trimmed n d)
def K (j : ℕ) : ℝ := x.M (j+1) x.a - x.M j x.a
def T (j : ℕ) : ℝ := x.M x.a (j+1) - x.M x.a j

theorem M_target : x.M x.b x.a = x.targetMultiplicity := by
  rw [M,trimmed_eq _ (Nat.mul_comm _ _)]; rfl

theorem M_source : x.M x.a x.b = x.sourceMultiplicity := by
  rw [M,trimmed_eq _ rfl]; rfl

theorem M_mono (hx : x.Legal) {n k : ℕ} (hn : x.a ≤ n) (hk : n ≤ k) :
    x.M n x.a ≤ x.M k x.a := by
  have h := x.trimmed_data hx hn le_rfl
  exact Int.cast_le.mpr (Highest.schur_outer _ _ h.1 h.2
    (x.trimmed_data hx (hn.trans hk) le_rfl).2 (by simp) hk)

theorem K_nonneg (hx : x.Legal) {j : ℕ} (hj : x.a ≤ j) : 0 ≤ x.K j :=
  sub_nonneg.mpr (x.M_mono hx hj (Nat.le_succ _))

theorem T_vanish (hx : x.Legal) {j : ℕ} (hj : x.a ≤ j) (hm : x.second ≤ j) :
    x.T j = 0 := by
  have hs := schurMultiplicity_stable_inner _ _ (x.trimmed_data hx le_rfl hj).2
    (x.trimmed_data hx le_rfl (hj.trans (Nat.le_succ _))).2 (by simp)
    (fun i => (x.trimmed_succ _ _ i).trans_le ((x.le_second i).trans hm)) (Nat.le_succ _)
  rw [T,M,M,hs,sub_self]

theorem increments :
    x.targetMultiplicity - x.sourceMultiplicity =
    ∑ j ∈ Ico x.a x.b, (x.K j - x.T j) := by
  unfold K T
  rw [sum_sub_distrib,sum_Ico_sub (fun i => x.M i x.a) x.a_le_b,
    sum_Ico_sub (fun i => x.M x.a i) x.a_le_b,M_source,M_target]
  ring

theorem comparison_of_increments (hx : x.Legal)
    (h : ∀ j, x.a ≤ j → j < min x.b x.second → x.T j ≤ x.K j) :
    x.sourceMultiplicity ≤ x.targetMultiplicity := by
  rw [← sub_nonneg, increments]
  refine sum_nonneg fun j hj => sub_nonneg.mpr ?_
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  rcases lt_or_ge j x.second with hm|hm
  · exact h _ h₁ (lt_min h₂ hm)
  · rw [x.T_vanish hx h₁ hm]
    exact x.K_nonneg hx h₁

end
end Foulkes.FixedScale.Configuration
