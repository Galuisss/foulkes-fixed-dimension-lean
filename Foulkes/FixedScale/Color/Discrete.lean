import Foulkes.FixedScale.Color.Tail

namespace Foulkes.FixedScale.Color
open Real Finset Foulkes.Finite
noncomputable section
variable {a b r : ℕ} {q θ δ M B m : ℝ} {v : Fin (r+2) → ℝ}

theorem shift_upper {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hθ : 0 ≤ θ) :
    shift θ x y ≤ (y-x)/x := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (thetaLog θ) (thetaLogDeriv θ) hxy
    (continuousOn_of_forall_continuousAt fun z hz => (hasDerivAt_thetaLog θ
      (hx.trans_le hz.1)).continuousAt)
    (fun z hz => hasDerivAt_thetaLog θ (hx.trans hz.1))
  have ht' := hx.trans ht.1
  have h : thetaLogDeriv θ t ≤ 1/t := by
    unfold thetaLogDeriv
    split
    · exact le_rfl
    · rename_i h
      have hpos := mul_pos (hθ.lt_of_ne (Ne.symm h)) ht'
      rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hpos)) ht']
      linarith only [add_one_le_exp (θ*t)]
  have hu := h.trans (div_le_div_of_nonneg_left zero_le_one hx ht.1.le)
  rw [he,div_le_iff₀ (sub_pos.mpr hxy),div_mul_eq_mul_div,one_mul] at hu
  exact hu

def gapLoss (a b : ℕ) (q : ℝ) (v : Fin (r+2) → ℝ) (f : Fin r → ℕ) :=
  binaryPressure a (parameter q v f) (tilt v) -
    binaryPressure b (parameter q v f - shift (tilt v) a b) (tilt v)

theorem integral_gain (ha : 0 < (a:ℝ)) (hab : (a:ℝ) < b) (ht : 0 ≤ tilt v)
    (hq : q < 0) (hδ : 0 < δ) (hv : ∀ i : Fin r, v i.succ.succ ≤ -δ)
    {f : Fin r → ℕ} (hf : f ∈ box r b) (h₀ : f ≠ 0)
    (hm : binaryPressureMass b (parameter q v f-shift (tilt v) a b) (tilt v) = m)
    (hM : (b:ℝ)+m ≤ M) (hB : |tilt v| * M ≤ B) :
    exp (-3*B)/M^2 * ((b:ℝ)-a) * m^2 / 2 +
      (a:ℝ)*shift (tilt v) a b + ((b:ℝ)-a)*q ≤ ∑ g ∈ box r b, gapLoss a b q v g := by
  rw [← sum_erase_add _ _ zero_mem]
  have hu := (positive_color ha hab.le ht (parameter_neg hq hδ hv f) hm hM hB).trans
    (single_le_sum (f:=gapLoss a b q v)
      (fun g _ => sub_nonneg.mpr (positive_color_weak ha hab.le ht (parameter_neg hq hδ hv g)))
      (mem_erase.mpr ⟨h₀,hf⟩))
  have hz := zero_color ha hab ht hq
  rw [gapLoss,parameter_zero]
  linarith only [hu,hz]

/-- Trial at the target spatial radii with a translated count radius.
The last term pays for all finite degree cuts simultaneously. -/
theorem discrete_gain (ha : 0 < (a:ℝ)) (hab : (a:ℝ) < b) (ht : 0 ≤ tilt v)
    (hq : q < 0) (hhead : v 0 = 0) (hδ : 0 < δ) (hv : ∀ i : Fin r, v i.succ.succ ≤ -δ)
    {f : Fin r → ℕ} (hf : f ∈ box r b) (h₀ : f ≠ 0)
    (hm : binaryPressureMass b (parameter q v f-shift (tilt v) a b) (tilt v) = m)
    (hM : (b:ℝ)+m ≤ M) (hB : |tilt v| * M ≤ B) :
    exp (-3*B)/M^2 * ((b:ℝ)-a) * m^2 / 2 +
      (a:ℝ)*shift (tilt v) a b + ((b:ℝ)-a)*q ≤
      discretePressure (fun i => exp (v i)) a (exp q) -
      discretePressure (fun i => exp (v i)) b (exp (q-shift (tilt v) a b)) +
      (shift (tilt v) a b + tilt v*((b:ℝ)-a))*tailBound r δ := by
  have hab' : a ≤ b := by exact_mod_cast hab.le
  have hs := shift_nonneg (θ:=tilt v) ha hab.le
  let u := shift (tilt v) a b
  let c := u + tilt v*((b:ℝ)-a)
  have hc : 0 ≤ c := add_nonneg hs (mul_nonneg ht (sub_nonneg.mpr hab.le))
  rw [pressure_sum hab' v hhead,pressure_sum (le_refl b) v hhead]
  have hi := integral_gain ha hab ht hq hδ hv hf h₀ hm hM hB
  have hg (g : Fin r → ℕ) : gapLoss a b q v g ≤
      mesh a (size g) (parameter q v g) (tilt v) -
        mesh b (size g) (parameter (q-u) v g) (tilt v) +
          c*((size g:ℝ)*binaryDensity (parameter q v g)) := by
    rw [show parameter (q-u) v g = parameter q v g-u by unfold parameter; ring]
    unfold gapLoss c u
    linarith only [truncated hab' ht (parameter_neg hq hδ hv g) hs (size g)]
  have hsum := sum_le_sum (s:=box r b) fun g _ => hg g
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at hsum
  exact hi.trans (hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (tail_sum hq hδ hv _) hc)))

end
end Foulkes.FixedScale.Color
