import Foulkes.FixedScale.Diagonal.Moment
import Foulkes.FixedScale.Diagonal.Coordinates

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology LargeBox
noncomputable section

variable {r : ℕ} {A C T Θ δ : ℝ}

/-- Products of affine functions of two scaled rows, allowing a constant count coordinate. -/
def rowPolynomial (a e : ℕ) (i j : Fin (r+3)) (u v B D : ℝ)
    (f : Fin (r+1) → ℕ) (k : ℕ) :=
  (u * atomCoord a e f k i+B)*(v * atomCoord a e f k j+D)

private theorem linearCoord_bound {a b e : ℕ} (ha : 0 < a) (hC : 0 ≤ C) (hb : (b:ℝ) ≤ C*a)
    (he : e ≤ b) {u B : ℝ} (hu : |u| ≤ 1) (hB : |B| ≤ 2)
    (f : Fin (r+1) → ℕ) {k : ℕ} (hk : k ≤ b) (i : Fin (r+3)) :
    |u * atomCoord a e f k i+B| ≤ (2*C+3)*(1+Color.size f) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hc := (mul_le_of_le_one_left (abs_nonneg _) hu).trans
    (atomCoord_abs_le ha hC hb he f hk i)
  have hf := Nat.cast_nonneg (α:=ℝ) (Color.size f)
  linarith only [hc,hB,hf]

private theorem rowPolynomial_bound {a b e : ℕ} (ha : 0 < a) (hC : 0 ≤ C) (hb : (b:ℝ) ≤ C*a)
    (he : e ≤ b) {u v B D : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hB : |B| ≤ 2) (hD : |D| ≤ 2)
    (f : Fin (r+1) → ℕ) {k : ℕ} (hk : k ≤ b) (i j : Fin (r+3)) :
    |rowPolynomial a e i j u v B D f k| ≤ (2*C+3)^2*(1+Color.size f)^2 := by
  rw [rowPolynomial,abs_mul]
  exact (mul_le_mul (linearCoord_bound ha hC hb he hu hB f hk i)
    (linearCoord_bound ha hC hb he hv hD f hk j) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem rowPolynomial_diff {a b e₁ e₂ : ℕ} (ha : 0 < a) (hC : 0 ≤ C) (hb : (b:ℝ) ≤ C*a)
    (hab : a ≤ b) (he₁ : e₁ ≤ b) (he : e₂ ≤ e₁) (hgap : e₁-e₂ ≤ b-a)
    {u v B D : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hB : |B| ≤ 2) (hD : |D| ≤ 2)
    (f : Fin (r+1) → ℕ) {k : ℕ} (hk : k ≤ b) (i j : Fin (r+3)) :
    |rowPolynomial a e₁ i j u v B D f k-rowPolynomial a e₂ i j u v B D f k| ≤
      (2*(2*C+3) * (((b:ℝ)-a)/a))*(1+Color.size f)^2 := by
  let M := (2*C+3)*(1+(Color.size f:ℝ))
  let g := ((b:ℝ)-a)/a
  have hg : 0 ≤ g := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) (Nat.cast_nonneg _)
  have hm : 0 ≤ M := by unfold M; positivity
  let U (e : ℕ) := u*atomCoord a e f k i+B
  let V (e : ℕ) := v*atomCoord a e f k j+D
  have hdiff (c d : ℝ) (hc : |c| ≤ 1) (l : Fin (r+3)) :
      |(c*atomCoord a e₁ f k l+d)-(c*atomCoord a e₂ f k l+d)| ≤ g := by
    rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (atomCoord_diff ha hab he hgap f k l)
  have hU : |U e₂| ≤ M := linearCoord_bound ha hC hb (he.trans he₁) hu hB f hk i
  have hV : |V e₁| ≤ M := linearCoord_bound ha hC hb he₁ hv hD f hk j
  change |U e₁*V e₁-U e₂*V e₂| ≤ _
  rw [show U e₁*V e₁-U e₂*V e₂ = (U e₁-U e₂)*V e₁+U e₂*(V e₁-V e₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (hdiff u B hu i) hV (abs_nonneg _) hg)
    (mul_le_mul hU (hdiff v D hv j) (abs_nonneg _) hm)).trans ?_
  have hnon := mul_nonneg (mul_nonneg hg hm) (Nat.cast_nonneg (α:=ℝ) (Color.size f))
  unfold M g at *
  linarith only [hnon]

variable {s : CaseSequence r}

theorem rowMoment_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (hE : Tendsto (fun t => displacement (s t) C) atTop (𝓝 0))
    {ρ q R Q : ℕ → ℝ}
    (hp : ∀ᶠ t in atTop, ρ t ∈ Set.Icc (0:ℝ) 1 ∧ q t ∈ Set.Icc 0 1 ∧
      R t ∈ Set.Icc 0 1 ∧ Q t ∈ Set.Icc 0 1)
    (hρq : Tendsto (fun t => ρ t-R t) atTop (𝓝 0))
    (hqQ : Tendsto (fun t => q t-Q t) atTop (𝓝 0))
    (k : ℕ) (i j : Fin (r+3)) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (B D : ℕ → ℝ) (hBD : ∀ᶠ t in atTop, |B t| ≤ 2 ∧ |D t| ≤ 2) :
    Tendsto (fun t =>
      (boseMoment (src (s t)) (s t).b ((s t).b-k)
        (rowPolynomial (s t).a ((s t).b-k) i j u v (B t) (D t)) (ρ t) (q t) -
      boseMoment (tgt (s t)) (s t).b ((s t).a-k)
        (rowPolynomial (s t).a ((s t).a-k) i j u v (B t) (D t)) (R t) (Q t))/(s t).a)
      atTop (𝓝 0) := by
  let g := ((poleGap A)^2)⁻¹
  let K := (2*C+3)^2
  let M := momentConstant (r+1) δ 3
  have hK : 0 ≤ K := sq_nonneg _
  have he : Tendsto (fun t => kernelError (s t) C (ρ t) (q t) (R t) (Q t)) atTop (𝓝 0) := by
    simpa only [kernelError,abs_zero,add_zero] using (hE.add hρq.abs).add hqQ.abs
  have hd := degreeGap_vanish hr
  have hη := hd.const_mul (2*(2*C+3))
  have hh := ((hd.const_mul (K*g)).add
    (((hη.mul_const g).add (he.const_mul (K*kernelLipschitz A))).const_mul 2)).const_mul M
  simp only [mul_zero,zero_mul,add_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [h,hb,hp,hBD] with t ht hb' hp' hBD'
  let x := s t
  have ha : 0 < x.a := by have := x.a_ge_two; omega
  have hgap : 0 ≤ ((x.b:ℝ)-x.a)/x.a :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr x.a_le_b)) x.a_pos.le
  rw [Real.norm_eq_abs]
  refine boseMoment_diff_bound ht.1 ht.2 hδ hC hb' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2
    (k:=k) (p:=2) hK (show 0 ≤ 2*(2*C+3)*(((x.b:ℝ)-x.a)/x.a) by positivity) _ _ ?_ ?_ ?_
  · intro f m hm
    exact rowPolynomial_bound ha hC hb' (Nat.sub_le _ _) hu hv hBD'.1 hBD'.2 f
      (hm.trans (Nat.sub_le _ _)) i j
  · intro f m hm
    have h := (Nat.sub_le x.a k).trans x.a_le_b
    exact rowPolynomial_bound ha hC hb' h hu hv hBD'.1 hBD'.2 f (hm.trans h) i j
  · intro f m hm
    exact rowPolynomial_diff ha hC hb' x.a_le_b (Nat.sub_le _ _) (Nat.sub_le_sub_right x.a_le_b _)
      (by have := x.a_le_b; omega) hu hv hBD'.1 hBD'.2 f
      (hm.trans ((Nat.sub_le _ _).trans x.a_le_b)) i j

end
end Foulkes.FixedScale.Diagonal
