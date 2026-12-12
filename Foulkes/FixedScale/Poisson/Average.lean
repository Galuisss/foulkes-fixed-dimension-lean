import Foulkes.FixedScale.Poisson.Center

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {A : ℝ}

def atomPhase (L : Fin (r+3) → ℕ) (v : Phases r) (i : Fin (r+3)) :=
  (((L i:ℝ)+1):ℂ) * (chord (tailPhase L v i)-1) - Complex.I*(L i:ℂ)*tailPhase L v i

theorem TailProfile.mean_limit (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hr : RowLimits s) (v : Phases r) {q : ℝ}
    (hq : Tendsto (fun t => (Z t).halfForm (blank B v)) atTop (𝓝 q)) :
    Tendsto (fun t => (Z t).averagedKernel (rowGroup s) ((Z t).scale v)) atTop
      (𝓝 ((exp (-q):ℂ) * ∏ i ∈ B, Complex.exp (atomPhase L v i))) := by
  apply LargeBox.mean_limit
  intro σ
  have h₁ := (hr.log_stable hz v σ).add (h.center_limit ha hz v hq)
  simp only [sub_add_cancel,zero_add] at h₁
  have h₂ := ((Complex.continuous_ofReal.tendsto _).comp
    (h.adjustment_limit Z ha v σ)).const_mul Complex.I
  have ht := (h₁.add h₂).cexp
  have he : (∑ i ∈ B, (((L i:ℝ)+1):ℂ)*jump (tailPhase L v i)) +
      Complex.I*(∑ i ∈ B,tailPhase L v i:ℝ) = ∑ i ∈ B, atomPhase L v i := by
    rw [Complex.ofReal_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro i _
    unfold jump atomPhase;push_cast;ring
  rw [add_assoc,he,Complex.exp_add,Complex.exp_sum,← Complex.ofReal_neg,← Complex.ofReal_exp] at ht
  simp only [analyticKernel,complexAdjustment_permute]
  exact ht

def rootLimit (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) (v : Phases r)
    (i j : Fin (r+3)) : ℂ :=
  if i ∈ B then ((((L i:ℝ)+1):ℂ)*chord (tailPhase L v i) -
      (((L j:ℝ)+1):ℂ)*chord (tailPhase L v j)) / ((((L i:ℝ)+1):ℂ)-(((L j:ℝ)+1):ℂ))
  else 1

def Saddle.frozenPair {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (B : Finset (Fin (r+3))) (v : Phases r) (i j : Fin (r+3)) : ℂ :=
  (chord (retained B v i) - z.quotientRadius i j*chord (retained B v j)) /
    (1-(z.quotientRadius i j:ℂ))

theorem Saddle.frozenFactor {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (B : Finset (Fin (r+3))) (v : Phases r) :
    z.weyl (retained B v) / z.leading =
      ∏ i, ∏ j ∈ Ioi i, z.frozenPair B v i j := by
  simp only [weyl,vandermondeFactor,leading,Complex.ofReal_prod,← prod_div_distrib]
  apply prod_congr rfl; intro i _
  apply prod_congr rfl; intro j _
  have hn := Complex.ofReal_ne_zero.mpr (exp_pos (z.v i)).ne'
  rw [frozenPair,z.gap_eq,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  conv_rhs => rw [← mul_div_mul_left _ _ hn,mul_sub]
  have he : (exp (z.v i):ℂ) * z.quotientRadius i j = (exp (z.v j):ℂ) := by
    rw [← Complex.ofReal_mul,quotientRadius,← exp_add,add_sub_cancel]
  conv_rhs => rw [← mul_assoc,he]
  rfl

end
end Foulkes.FixedScale.LargeBox
