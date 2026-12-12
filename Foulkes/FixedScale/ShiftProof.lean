import Foulkes.FixedScale.ShiftDense.Comparison
import Foulkes.FixedScale.ShiftSparse.Regime

namespace Foulkes.FixedScale
open Filter Topology Real Parts ShiftSparse Uncapped Spatial
noncomputable section
variable {r : ℕ} {s : CaseSequence r}

theorem layer_realization (r : ℕ) : LayerRealizationInput r :=
  fun x j n ρ => layer_le_targetLayers_of_room x j n (ρ:=ρ)

/-- In the sparse range a failure selects a single shell. Its remaining
degree is either comparable to the third row or large enough for the
uncapped two-box correction. -/
theorem shift_sparse_steps (ha : Tendsto (fun n => (s n).a) atTop atTop)
    (hn : ∀ n, (s n).Normal)
    (hm : Tendsto (fun n => (s n).m/((s n).a:ℝ)^2) atTop (𝓝 0))
    (hR : Tendsto (fun n => (s n).scale/(s n).a) atTop (𝓝 0))
    (hH : Tendsto (fun n => (s n).hScale/log (s n).a) atTop atTop) :
    ∀ᶠ n in atTop, ∀ j, (s n).a ≤ j → j < min (s n).b (s n).second →
      (s n).a ≤ 3*((s n).second-(j+1)+(s n).tail) → StepEstimate (s n) j := by
  by_contra he
  obtain ⟨φ,hφ,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  push Not at hfail
  choose j hj hh hcap hbad using hfail
  let x := s ∘ φ
  let D (n : ℕ) := (radialDegree (x n) (j n):ℝ)/(x n).k
  have ht := hφ.tendsto_atTop
  have hv : ∀ᶠ n in atTop, (x n).a ≤ j n ∧ j n < min (x n).b (x n).second :=
    Eventually.of_forall fun n => ⟨hj n,hh n⟩
  have hc : ∀ᶠ n in atTop, (x n).a ≤ 3*(radialDegree (x n) (j n)+(x n).tail) :=
    Eventually.of_forall hcap
  rcases bounded_or_subseq_tendsto_atTop D with ⟨K,_,hK⟩|⟨ψ,hψ,hD⟩
  · have hd : ∀ᶠ n in atTop, (radialDegree (x n) (j n):ℝ) ≤ K*(x n).k := by
      filter_upwards [hK] with n ht
      exact (div_le_iff₀ (zero_lt_two.trans_le (hn (φ n)).2.1)).mp ht
    obtain ⟨n,h⟩ := (sparse_step_eventually (localCountInput r) (layer_realization r)
      x j (ha.comp ht) (fun _ => hn _) (Configuration.legal_eventually (hm.comp ht))
      (hR.comp ht) hv hc ⟨K,hd⟩).exists
    exact hbad n h
  have hu := hψ.tendsto_atTop
  obtain ⟨n,h⟩ := (extra_step_eventually (localLowerInput r) (x ∘ ψ) (j ∘ ψ)
    (ha.comp (ht.comp hu)) (fun _ => hn _) (hm.comp (ht.comp hu)) (hR.comp (ht.comp hu))
    (hH.comp (ht.comp hu)) (hu.eventually hv) (hu.eventually hc) hD).exists
  exact hbad (ψ n) h

theorem shift_estimates (r : ℕ) : ShiftInput r := by
  intro s ha hn hm hR hH
  rcases tendsto_zero_or_subseq_boundedBelow (fun n => (s n).scale/(s n).a)
    (fun n => div_nonneg (s n).scale_pos.le (s n).a_pos.le) with hr|⟨φ,hφ,κ,hκ,hl⟩
  · exact ⟨id,strictMono_id,0,1,zero_lt_one,(shift_sparse_steps ha hn hm hr hH).mono
      fun _ ht => Or.inr ht⟩
  obtain ⟨C,hC,hb⟩ := hR
  have ht := hφ.tendsto_atTop
  have hg : ShiftDense.DenseRegime (s ∘ φ) κ C := ⟨ha.comp ht,fun _ => hn _,hm.comp ht,hκ,hC,
    Eventually.of_forall fun n => (le_div_iff₀ (s (φ n)).a_pos).mp (hl n),
    ht.eventually hb,hH.comp ht⟩
  obtain ⟨ψ,hψ,D,c,hc,he⟩ := ShiftDense.dense_estimates hg
  exact ⟨φ ∘ ψ,hφ.comp hψ,D,c,hc,he.mono fun _ ht => Or.inl ht⟩

/-- Comparison in the shifted range, with no local analytic inputs. -/
theorem shift_comparison_eventually (ha : Tendsto (fun n => (s n).a) atTop atTop)
    (hn : ∀ n, (s n).Normal)
    (hm : Tendsto (fun n => (s n).m/((s n).a:ℝ)^2) atTop (𝓝 0))
    (hR : UpperBound (fun n => (s n).scale) (fun n => (s n).a))
    (hH : Tendsto (fun n => (s n).hScale/log (s n).a) atTop atTop) :
    ∀ᶠ n in atTop, (s n).sourceMultiplicity ≤ (s n).targetMultiplicity :=
  Parts.shift_comparison (shift_estimates r) ha hn hm hR hH

end
end Foulkes.FixedScale
