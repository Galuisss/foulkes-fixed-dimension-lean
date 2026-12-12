import Foulkes.FixedScale.Diagonal.BoseSum
import Foulkes.FixedScale.Diagonal.Prefactor

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r} {A C T Θ δ : ℝ}

def markDegree (m : Option (Fin (r+1))) : ℕ := m.elim 0 (fun _ => 1)

def markRadius (z : Saddle x n d) (m : Option (Fin (r+1))) : ℝ :=
  m.elim 1 (fun i => exp (z.v i.succ.succ))

theorem markRadius_pos (z : Saddle x n d) (m : Option (Fin (r+1))) : 0 < markRadius z m := by
  cases m with
  | none => exact zero_lt_one
  | some i => exact exp_pos _

theorem markRadius_unit (z : Saddle x n d) (m : Option (Fin (r+1))) :
    markRadius z m ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(markRadius_pos z m).le,?_⟩
  cases m with
  | none => exact le_rfl
  | some i => exact exp_le_one_iff.mpr (z.v_nonpos i.succ.succ)

def markOf (i : Fin (r+3)) : Option (Fin (r+1)) :=
  Fin.cases none (Fin.cases none some) i

theorem markOf_eq_some {i : Fin (r+3)} {k : Fin (r+1)} (h : markOf i = some k) :
    i = k.succ.succ := by
  cases i using Fin.cases with
  | zero => simp [markOf] at h
  | succ i =>
    cases i using Fin.cases with
    | zero => change none = some k at h; contradiction
    | succ i =>
      change some i = some k at h
      cases h
      rfl

theorem markBose_eq (z : Saddle x n d) {b : ℕ} (hb : d ≤ b)
    (i j : Fin (r+3)) (u v B D q : ℝ) (m : Option (Fin (r+1)))
    (hz : ∀ k : Fin (r+1), m = some k → ∀ α : InnerWeights (r+3) d,
      α.val k.succ.succ = 0 → atomCoefficient x.a i j u v B D α = 0) :
    boseSum z i j u v B D q / markRadius z m =
      boseMoment z b (d-markDegree m)
        (rowPolynomial x.a (d-markDegree m) i j u v
          (B+u*atomBump m i) (D+v*atomBump m j)) (markRadius z m) q := by
  cases m with
  | none => simpa [markDegree, markRadius, atomBump] using boseSum_unmarked z hb i j u v B D q
  | some k =>
    change _ / exp (z.v k.succ.succ) = _
    rw [boseSum_marked z ((Nat.sub_le _ _).trans hb) i j u v B D q k (hz k rfl),
      mul_comm, mul_div_cancel_right₀ _ (exp_pos (z.v k.succ.succ)).ne']
    rfl

variable {s : CaseSequence r}

theorem markRadius_ratio (hv : ∀ i : Fin (r+3),
    Tendsto (fun t => (src (s t)).v i-(tgt (s t)).v i) atTop (𝓝 0))
    (m : Option (Fin (r+1))) :
    Tendsto (fun t => markRadius (src (s t)) m/markRadius (tgt (s t)) m) atTop (𝓝 1) := by
  cases m with
  | none => simp [markRadius]
  | some k => exact radiusRatio_limit (hv k.succ.succ)

theorem markRadius_sub (hv : ∀ i : Fin (r+3),
    Tendsto (fun t => (src (s t)).v i-(tgt (s t)).v i) atTop (𝓝 0))
    (m : Option (Fin (r+1))) :
    Tendsto (fun t => markRadius (src (s t)) m-markRadius (tgt (s t)) m) atTop (𝓝 0) := by
  cases m with
  | none => simp [markRadius]
  | some k =>
    have ht := (hv k.succ.succ).abs
    simp only [abs_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards with t
    have he : exp (max ((src (s t)).v k.succ.succ) ((tgt (s t)).v k.succ.succ)) ≤ 1 :=
      exp_le_one_iff.mpr (max_le ((src (s t)).v_nonpos _) ((tgt (s t)).v_nonpos _))
    change ‖exp ((src (s t)).v k.succ.succ)-exp ((tgt (s t)).v k.succ.succ)‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (exp_abs_sub_le _ _).trans (mul_le_of_le_one_left (abs_nonneg _) he)

theorem markedBose_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (hE : Tendsto (fun t => displacement (s t) C) atTop (𝓝 0))
    (hv : ∀ i : Fin (r+3), Tendsto (fun t => (src (s t)).v i-(tgt (s t)).v i) atTop (𝓝 0))
    {q Q : ℕ → ℝ} (hp : ∀ᶠ t in atTop, q t ∈ Set.Icc (0:ℝ) 1 ∧ Q t ∈ Set.Icc 0 1)
    (hqQ : Tendsto (fun t => q t-Q t) atTop (𝓝 0))
    (i j : Fin (r+3)) {u v : ℝ} (hu : |u| ≤ 1) (hv' : |v| ≤ 1)
    (m : Option (Fin (r+1))) (B D : ℕ → ℝ)
    (hBD : ∀ᶠ t in atTop, |B t+u*atomBump m i| ≤ 2 ∧ |D t+v*atomBump m j| ≤ 2)
    (hz : ∀ t k, m = some k → ∀ (d' : ℕ) (α : InnerWeights (r+3) d'),
      α.val k.succ.succ = 0 → atomCoefficient (s t).a i j u v (B t) (D t) α = 0) :
    Tendsto (fun t =>
      ((boseSum (src (s t)) i j u v (B t) (D t) (q t) / markRadius (src (s t)) m) -
       (boseSum (tgt (s t)) i j u v (B t) (D t) (Q t) / markRadius (tgt (s t)) m))/(s t).a)
      atTop (𝓝 0) := by
  have hlim := rowMoment_vanish h hδ hC hb hr hE (ρ:=fun t => markRadius (src (s t)) m)
    (R:=fun t => markRadius (tgt (s t)) m) (q:=q) (Q:=Q)
    (hp.mono fun t ht => ⟨markRadius_unit _ _,ht.1,markRadius_unit _ _,ht.2⟩)
    (markRadius_sub hv m) hqQ (markDegree m) i j hu hv'
    (fun t => B t+u*atomBump m i) (fun t => D t+v*atomBump m j) hBD
  refine hlim.congr (fun t => ?_)
  rw [markBose_eq (src (s t)) le_rfl _ _ _ _ _ _ _ m (fun k hk α ha => hz t k hk _ α ha),
    markBose_eq (tgt (s t)) (s t).a_le_b _ _ _ _ _ _ _ m (fun k hk α ha => hz t k hk _ α ha)]

end
end Foulkes.FixedScale.Diagonal
