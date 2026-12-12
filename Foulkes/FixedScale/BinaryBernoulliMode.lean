import Foulkes.FixedScale.BinaryCalibration

namespace Foulkes.FixedScale

/-- A local sign rule for a nonnegative log-concave sequence at two
consecutive entries. -/
theorem logConcave_preceding_le {u v w : ℝ} (hv : 0 < v)
    (hvw : v ≤ w) (hlc : u*w ≤ v^2) : u ≤ v := by
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h hv
  have hu : 0 ≤ u := hv.le.trans h.le
  nlinarith only [hh, mul_le_mul_of_nonneg_left hvw hu, hlc]

theorem logConcave_following_le {u v w : ℝ} (hv : 0 < v)
    (hvu : v ≤ u) (hlc : u*w ≤ v^2) : w ≤ v := by
  rw [mul_comm] at hlc
  exact logConcave_preceding_le hv hvu hlc

/-- Bernoulli deletion identities and log-concavity of the deleted laws
place an interior integer mean at a local maximum of the count law. -/
theorem bernoulli_integerMean_local_mode {ι : Type*} [Fintype ι] [Nonempty ι]
    (p lo mid hi top : ι → ℝ) {mPrev m mNext : ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hm : ∀ i, 0 < mid i ∧ 0 < hi i)
    (hlcPrev : ∀ i, lo i*hi i ≤ (mid i)^2)
    (hlcNext : ∀ i, mid i*top i ≤ (hi i)^2)
    (hdPrev : ∀ i, mPrev = (1-p i)*mid i + p i*lo i)
    (hd : ∀ i, m = (1-p i)*hi i + p i*mid i)
    (hdNext : ∀ i, mNext = (1-p i)*top i + p i*hi i)
    (hmean : ∑ i, p i*(1-p i)*(hi i-mid i) = 0) :
    mPrev ≤ m ∧ mNext ≤ m := by
  have hw (i : ι) : 0 < p i*(1-p i) := mul_pos (hp i).1 (sub_pos.mpr (hp i).2)
  constructor
  · by_contra! h
    have hdir (i : ι) : hi i ≤ mid i := by
      by_contra! hh
      have hprev := logConcave_preceding_le (hm i).1 hh.le (hlcPrev i)
      have hmix : mPrev < m := by
        rw [hdPrev i, hd i]
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hh (sub_pos.mpr (hp i).2))
          (mul_le_mul_of_nonneg_left hprev (hp i).1.le)
      exact (not_lt_of_ge h.le) hmix
    have heq (i : ι) : hi i = mid i := by
      by_contra! hne
      have hn : ∀ j, p j*(1-p j)*(hi j-mid j) ≤ 0 := fun j ↦
        mul_nonpos_of_nonneg_of_nonpos (hw j).le (sub_nonpos.mpr (hdir j))
      have hterm : p i*(1-p i)*(hi i-mid i) < 0 :=
        mul_neg_of_pos_of_neg (hw i) (sub_neg.mpr (lt_of_le_of_ne (hdir i) hne))
      have hsum : (∑ j, p j*(1-p j)*(hi j-mid j)) < ∑ _ : ι, (0 : ℝ) :=
        Finset.sum_lt_sum (fun j _ ↦ hn j) ⟨i, Finset.mem_univ _, hterm⟩
      simp [hmean] at hsum
    obtain ⟨i⟩ : Nonempty ι := inferInstance
    have hprev := logConcave_preceding_le (hm i).1 (heq i).ge (hlcPrev i)
    have hs : mPrev ≤ m := by
      rw [hdPrev i, hd i, heq i]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hprev (hp i).1.le) _
    exact h.not_ge hs
  · by_contra! h
    have hdir (i : ι) : mid i ≤ hi i := by
      by_contra! hh
      have hnext := logConcave_following_le (hm i).2 hh.le (hlcNext i)
      have hmix : mNext < m := by
        rw [hdNext i, hd i]
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hnext (sub_pos.mpr (hp i).2).le)
          (mul_lt_mul_of_pos_left hh (hp i).1)
      exact (not_lt_of_ge h.le) hmix
    have heq (i : ι) : mid i = hi i := by
      by_contra! hne
      have hn : ∀ j, 0 ≤ p j*(1-p j)*(hi j-mid j) := fun j ↦
        mul_nonneg (hw j).le (sub_nonneg.mpr (hdir j))
      have hterm : 0 < p i*(1-p i)*(hi i-mid i) :=
        mul_pos (hw i) (sub_pos.mpr (lt_of_le_of_ne (hdir i) hne))
      exact (ne_of_gt (Finset.sum_pos' (fun j _ ↦ hn j) ⟨i, Finset.mem_univ _, hterm⟩)) hmean
    obtain ⟨i⟩ : Nonempty ι := inferInstance
    have hnext := logConcave_following_le (hm i).2 (heq i).ge (hlcNext i)
    have hs : mNext ≤ m := by
      rw [hdNext i, hd i, heq i]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hnext (sub_pos.mpr (hp i).2).le) _
    exact h.not_ge hs

/-- On an integer interval of positive log-concave masses, a local
maximum bounds all masses in the interval. -/
theorem logConcave_global_mode {m : ℤ → ℝ} {a b n : ℤ}
    (ha : a ≤ n) (hb : n ≤ b) (hpos : ∀ k ∈ Set.Icc a b, 0 < m k)
    (hlc : ∀ k, m (k-1)*m (k+1) ≤ (m k)^2)
    (hleft : m (n-1) ≤ m n) (hright : m (n+1) ≤ m n) :
    ∀ k ∈ Set.Icc a b, m k ≤ m n := by
  have hL (d : ℕ) (hd : a ≤ n-d) :
      m (n-d-1) ≤ m (n-d) ∧ m (n-d) ≤ m n := by
    induction d with
    | zero => simpa using hleft
    | succ d ih =>
      have hd' : a ≤ n-(d : ℤ) := by omega
      obtain ⟨hp, hmode⟩ := ih hd'
      have hpos' := hpos (n-(d+1 : ℕ)) ⟨hd, by omega⟩
      have he₁ : n-(d+1 : ℕ) = n-d-1 := by omega
      have he₂ : n-(d+1 : ℕ)+1 = n-d := by omega
      exact ⟨logConcave_preceding_le hpos' (by rw [he₂, he₁]; exact hp) (hlc _),
        (by simpa only [he₁] using hp.trans hmode)⟩
  have hR (d : ℕ) (hd : n+d ≤ b) :
      m (n+d+1) ≤ m (n+d) ∧ m (n+d) ≤ m n := by
    induction d with
    | zero => simpa using hright
    | succ d ih =>
      have hd' : n+(d : ℤ) ≤ b := by omega
      obtain ⟨hp, hmode⟩ := ih hd'
      have hpos' := hpos (n+(d+1 : ℕ)) ⟨by omega, hd⟩
      have he₁ : n+(d+1 : ℕ) = n+d+1 := by omega
      have he₂ : n+(d+1 : ℕ)-1 = n+d := by omega
      exact ⟨logConcave_following_le hpos' (by rw [he₂, he₁]; exact hp) (hlc _),
        (by simpa only [he₁] using hp.trans hmode)⟩
  intro k hk
  obtain ⟨hak,hkb⟩ := hk
  by_cases hkn : k ≤ n
  · have he : n-((n-k).toNat : ℤ) = k := by omega
    simpa only [he] using (hL (n-k).toNat (by rwa [he])).2
  · have he : n+((k-n).toNat : ℤ) = k := by omega
    simpa only [he] using (hR (k-n).toNat (by rwa [he])).2

/-- Concentration in a radius-(R) interval around a mode gives
a pointwise lower bound from the second moment. -/
theorem mode_mass_lower {m : ℕ → ℝ} {n N R : ℕ} (hR : 0 < R)
    (hpos : ∀ k < N, 0 ≤ m k) (hmass : (∑ k ∈ Finset.range N, m k) = 1)
    (hvariance : (∑ k ∈ Finset.range N, ((k : ℝ)-n)^2*m k) ≤ (R : ℝ)^2/2)
    (hmode : ∀ k < N, m k ≤ m n) (hn : n < N) :
    1/(2*(2*(R : ℝ)+1)) ≤ m n := by
  let S := Finset.range N
  let B := Finset.Icc (n-R) (n+R)
  let G := S ∩ B
  have hG : G ⊆ S := Finset.inter_subset_left
  have hrad (k : ℕ) (hk : k ∈ S \ G) : (R : ℝ)^2 ≤ ((k : ℝ)-n)^2 := by
    obtain ⟨hkS,hkG⟩ := Finset.mem_sdiff.mp hk
    have hkB : k ∉ B := fun hb ↦ hkG (Finset.mem_inter.mpr ⟨hkS,hb⟩)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hkB
    rcases hkB with h | h
    · have ha : k+R ≤ n := by omega
      have ha' : (k : ℝ) + R ≤ n := by exact_mod_cast ha
      nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (R : ℝ)+n-k by linarith)
        (show (0 : ℝ) ≤ (n : ℝ)-k-R by linarith)]
    · have ha : (n : ℝ) + R ≤ k := by exact_mod_cast h.le
      nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (R : ℝ)+k-n by linarith)
        (show (0 : ℝ) ≤ (k : ℝ)-n-R by linarith)]
  have hR₀ : 0 < (R : ℝ) := by exact_mod_cast hR
  have hout : (∑ k ∈ S \ G, m k) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR₀)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ S \ G, ((k : ℝ)-n)^2*m k := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hrad k hk) ?_
        exact hpos k (Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1)
      _ ≤ ∑ k ∈ S, ((k : ℝ)-n)^2*m k := Finset.sum_le_sum_of_subset_of_nonneg
        Finset.sdiff_subset (fun k hk _ ↦ mul_nonneg (sq_nonneg _) (hpos k (Finset.mem_range.mp hk)))
      _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, S] using hvariance
  have hin : (1 : ℝ)/2 ≤ ∑ k ∈ G, m k := by
    have h := Finset.sum_sdiff hG (f := m)
    rw [show (∑ k ∈ S, m k) = 1 from hmass] at h
    linarith only [h,hout]
  have hcard : G.card ≤ 2*R+1 := by
    calc
      _ ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ _ := by
        dsimp [B]
        rw [Nat.card_Icc]
        omega
  have hbound : (∑ k ∈ G, m k) ≤ (2*(R : ℝ)+1)*m n := by
    calc
      _ ≤ ∑ _ ∈ G, m n := Finset.sum_le_sum fun k hk ↦ hmode k (Finset.mem_range.mp (hG hk))
      _ = (G.card : ℝ)*m n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hpos n hn)
  apply (div_le_iff₀ (by positivity : 0 < 2*(2*(R : ℝ)+1))).2
  linarith only [hin.trans hbound]

end Foulkes.FixedScale
