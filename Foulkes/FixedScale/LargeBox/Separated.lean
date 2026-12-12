import Foulkes.FixedScale.LargeBox.WeylMass

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology MeasureTheory OAI.Problem346.FiniteCharacter
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
  {A C : ℝ}

def Saddle.scaleFactor {n d : ℕ} {x : Configuration r} (z : Saddle x n d) :=
  exp z.exponent * z.prefactor

theorem Saddle.scaleFactor_pos {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (h : z.Regular A) : 0 < z.scaleFactor :=
  mul_pos (exp_pos _) (z.prefactor_pos h)

theorem Saddle.ratio_eq {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (h : z.Regular A) :
    (schurMultiplicity n d x.rows:ℝ) / z.scaleFactor = z.fullMass.re := by
  rw [div_eq_iff (z.scaleFactor_pos h).ne',z.inversion,z.mass_split h,Saddle.scaleFactor]
  ring

/-- Direct Schur local limit away from the row walls. The normalizing
factor includes the true finite saddle and its real Vandermonde. -/
theorem separated_limit (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z)
    (hs : Separated Z) (hN : Tendsto N atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => (schurMultiplicity (N (φ t)) (D (φ t)) (s (φ t)).rows:ℝ) /
        (Z (φ t)).scaleFactor) atTop (𝓝 c) := by
  obtain ⟨φ,hφ,B,hpos,hq⟩ := form_subsequence Z h
  let Y : ∀ t, Saddle (s (φ t)) (N (φ t)) (D (φ t)) := fun t => Z (φ t)
  have ht := hφ.tendsto_atTop
  have hy : Growing Y := fun i => (hg i).comp ht
  have hw : Separated Y := fun i j hij => (hs i j hij).comp ht
  have hl := full_limit (ht.eventually h) hy hw (hN.comp ht) hC (ht.eventually hd) hq
  refine ⟨φ,hφ,∫ v, exp (-B v v),realGaussian_positive volume B hpos,?_⟩
  have hh := Complex.continuous_re.continuousAt.tendsto.comp hl
  rw [Complex.ofReal_re] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually h] with t hreg
  exact ((Z _).ratio_eq hreg).symm

theorem separated_positive (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z)
    (hs : Separated Z) (hN : Tendsto N atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t) :
    ∀ᶠ t in atTop, 0 < schurMultiplicity (N t) (D t) (s t).rows := by
  by_contra hh
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  let Y : ∀ t, Saddle (s (φ t)) (N (φ t)) (D (φ t)) := fun t => Z (φ t)
  have ht := hφ.tendsto_atTop
  have hy : Growing Y := fun i => (hg i).comp ht
  have hw : Separated Y := fun i j hij => (hs i j hij).comp ht
  obtain ⟨ψ,hψ,c,hc,hl⟩ := separated_limit (ht.eventually h) hy hw (hN.comp ht) hC (ht.eventually hd)
  obtain ⟨t,ht₁,ht₂⟩ := ((hl.eventually (lt_mem_nhds hc)).and
    (hψ.tendsto_atTop.eventually (ht.eventually h))).exists
  have he := (div_pos_iff_of_pos_right ((Y (ψ t)).scaleFactor_pos ht₂)).mp ht₁
  exact hbad (ψ t) (by exact_mod_cast he)

end
end Foulkes.FixedScale.LargeBox
