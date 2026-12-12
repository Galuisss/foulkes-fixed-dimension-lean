import Foulkes.FixedScale.Color.Parameters

namespace Foulkes.FixedScale.Color
open Real Finset Foulkes.Finite LargeBox
noncomputable section
variable {r n d l : ℕ} {x : Configuration r} {C T Θ q : ℝ}

def single (r h : ℕ) (i : Fin (r+1)) := if i=0 then h else 0

@[simp] theorem single_zero (h : ℕ) : single r h 0 = h := by simp [single]
@[simp] theorem single_size (h : ℕ) : size (single r h) = h := by simp [size,single]
@[simp] theorem single_param (h : ℕ) (v : Fin (r+3) → ℝ) :
    parameter q v (single r h) = q+h*v (second r) := by simp [single,parameter,second]

theorem single_mem {h : ℕ} (hh : h ≤ d) : single r h ∈ box (r+1) d := by
  apply Fintype.mem_piFinset.mpr
  intro i
  simp only [single,mem_range]
  split <;> omega

theorem single_injective : Function.Injective (single r) :=
  fun _ _ h => by simpa using congrFun h 0

theorem tilt_nonneg (z : Saddle x n d) : 0 ≤ tilt z.v := neg_nonneg.mpr (z.v_nonpos _)

/-- Each of the first l colors in the third letter alone packs at least
a/2 monomials supported on the first three letters. -/
theorem tail_separation (z : Saddle x n d) (hn : (n:ℝ) ≤ C*x.a)
    (hu : -T ≤ z.u) (ht : tilt z.v * x.a ≤ Θ)
    (hl : 2*C < (l:ℝ)*exp (-T-1-Θ)) (hla : 2*l ≤ x.a) :
    ∀ i : Fin (r+1), z.v i.succ.succ ≤ -(1/(l:ℝ)) := by
  intro i
  have hsort : z.v i.succ.succ ≤ z.v (second r) :=
    z.data.2.1 (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))
  refine hsort.trans ?_
  by_contra! h
  have hc : 0 < C := pos_of_mul_pos_left (z.n_pos.trans_le hn) x.a_pos.le
  have hlp : 0 < (l:ℝ) := pos_of_mul_pos_left (by linarith only [hc,hl]) (exp_pos _).le
  let g (f : Fin (r+1) → ℕ) := ∑ j ∈ range (d+1-size f), exp (parameter z.u z.v f - tilt z.v*j)
  have hmass (k : ℕ) (hk : k ∈ range l) : (x.a:ℝ)/2 * exp (-T-1-Θ) ≤ g (single r k) := by
    have hkn := mem_range.mp hk
    have hkl : (k:ℝ) ≤ l := by exact_mod_cast hkn.le
    have harg : -1 ≤ k*z.v (second r) := by
      have hw := (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg k)).trans' (mul_le_mul_of_nonpos_right
        hkl (neg_nonpos.mpr (one_div_nonneg.mpr hlp.le)))
      rwa [mul_neg,mul_one_div,div_self hlp.ne'] at hw
    have hdiam : (x.a:ℝ)/2 ≤ (↑(x.a+1-k:ℕ):ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast (show x.a ≤ (x.a+1-k)*2 by omega)
    unfold g
    simp only [single_param,single_size]
    have hd := z.hd
    calc
      _ ≤ (↑(x.a+1-k:ℕ):ℝ) * exp (-T-1-Θ) :=
        mul_le_mul_of_nonneg_right hdiam (exp_pos _).le
      _ = ∑ _j ∈ range (x.a+1-k), exp (-T-1-Θ) := by simp
      _ ≤ ∑ j ∈ range (x.a+1-k), exp (z.u + k*z.v (second r) - tilt z.v*j) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hle : (j:ℝ) ≤ x.a := by exact_mod_cast (show j ≤ x.a by omega)
        exact exp_le_exp.mpr (by linarith only [hu,harg,ht,
          mul_le_mul_of_nonneg_left hle (tilt_nonneg z)])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => (exp_pos _).le
  have hsum := sum_le_sum (s:=range l) hmass
  rw [sum_const,card_range,nsmul_eq_mul,← sum_image single_injective.injOn] at hsum
  have hsub : (range l).image (single r) ⊆ box (r+1) d := by
    intro f hf
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hf
    have := mem_range.mp hk
    have := z.hd
    exact single_mem (by omega)
  have hcnt := z.exp_count
  rw [color_sum (le_refl d) z.v z.eqs.1 z.u exp] at hcnt
  have hupper : ∑ f ∈ box (r+1) d, g f ≤ C*x.a := hcnt.trans hn
  have hfinal := hsum.trans ((sum_le_sum_of_subset_of_nonneg hsub (f:=g)
    (fun f _ _ => sum_nonneg fun _ _ => (exp_pos _).le)).trans hupper)
  linarith only [hfinal,mul_lt_mul_of_pos_right hl x.a_pos]

end
end Foulkes.FixedScale.Color
