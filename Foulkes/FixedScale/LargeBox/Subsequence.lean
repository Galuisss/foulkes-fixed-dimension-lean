import Foulkes.FixedScale.LargeBox.Bilinear

namespace Foulkes.FixedScale.LargeBox
open Finset Real MeasureTheory Filter Topology
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {N D : ℕ → ℕ}
    (Z : ∀ t, Saddle (s t) (N t) (D t)) {A : ℝ}

theorem form_subsequence (h : ∀ᶠ t in atTop, (Z t).Regular A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B : LinearMap.BilinForm ℝ (Phases r),
      (∀ v, v ≠ 0 → 0 < B v v) ∧
      ∀ v, Tendsto (fun t => (Z (φ t)).halfForm v) atTop (𝓝 (B v v)) := by
  let m := Saddle.matrixBound r A
  let u : Fin (r+3) → Fin (r+3) → ℝ := fun _ _ => -m
  let w : Fin (r+3) → Fin (r+3) → ℝ := fun _ _ => m
  have hp : ∀ᶠ t in atTop, (Z t).matrix ∈ Set.Icc u w :=
    h.mono fun t ht => ⟨fun i j => (abs_le.mp ((Z t).matrix_entry ht i j)).1,
      fun i j => (abs_le.mp ((Z t).matrix_entry ht i j)).2⟩
  obtain ⟨M,_,φ,hφ,hM⟩ := isCompact_Icc.tendsto_subseq' hp.frequently
  let B := Matrix.toBilin' (R₁:=ℝ) (n:=Fin (r+3)) (Matrix.of M)
  have hq (v : Phases r) : Tendsto (fun t => (Z (φ t)).halfForm v) atTop (𝓝 (B v v)) := by
    have he (t) : (Z (φ t)).halfForm v =
        ∑ i, ∑ j, v i * (Z (φ t)).matrix i j * v j := by
      rw [← (Z _).bilinear_diag,← Matrix.toBilin'_toMatrix' (Z (φ t)).bilinear,
        Matrix.toBilin'_apply]
      rfl
    simp_rw [he]
    unfold B
    rw [Matrix.toBilin'_apply]
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) j)).const_mul (v i)).mul_const (v j)
  refine ⟨φ,hφ,B,?_,hq⟩
  intro v hv
  have hle : ‖v‖^2 ≤ 18*A*Saddle.phaseBound r*(B v v) :=
    ge_of_tendsto ((hq v).const_mul _) ((hφ.tendsto_atTop.eventually h).mono
      (fun t ht => (Z (φ t)).half_lower ht v))
  have hA := zero_lt_one.trans_le h.exists.choose_spec.one
  have := Saddle.phaseBound_pos (r:=r)
  exact pos_of_mul_pos_right ((sq_pos_of_pos (norm_pos_iff.mpr hv)).trans_le hle) (by positivity)

def Saddle.normalizedIntegral {n d : ℕ} {x : Configuration r} (z : Saddle x n d) :=
  (∏ i, z.sizes i) • ∫ v, z.kernel v

/-- The centered Euler integral has a positive Gaussian limit along a
subsequence, with no assumptions on the ratios between growing rows. -/
theorem positive_kernel_limit (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => (Z (φ t)).normalizedIntegral) atTop (𝓝 (c:ℂ)) := by
  obtain ⟨φ,hφ,B,hpos,hq⟩ := form_subsequence Z h
  let Y : ∀ t, Saddle (s (φ t)) (N (φ t)) (D (φ t)) := fun t => Z (φ t)
  have hy : Growing Y := fun i => (hg i).comp hφ.tendsto_atTop
  refine ⟨φ,hφ,∫ v, exp (-B v v),realGaussian_positive volume B hpos,?_⟩
  exact integral_limit Y (hφ.tendsto_atTop.eventually h) hy hq

end
end Foulkes.FixedScale.LargeBox
