import Foulkes.FixedScale.Diagonal.PoissonRow

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology MeasureTheory LargeBox
open scoped Matrix
noncomputable section

variable {n : ℕ}

/-- A determinant whose rows depend on separate real variables integrates row by row. -/
theorem integral_separate_rows (F : Fin n → Fin n → ℝ → ℂ)
    (hF : ∀ i j, Integrable (F i j)) :
    (∫ u : Fin n → ℝ, (Matrix.of fun i j => F i j (u i)).det) =
      (Matrix.of fun i j => ∫ u, F i j u).det := by
  have hdet (M : Matrix (Fin n) (Fin n) ℂ) :
      M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i, M i (σ i) := by
    rw [← Matrix.det_transpose M,Matrix.det_apply']
    rfl
  simp only [hdet,Matrix.of_apply]
  rw [integral_finsetSum univ]
  · apply sum_congr rfl
    intro σ _
    rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (fun i => F i (σ i))]
  · intro σ _
    exact (Integrable.fintype_prod (μ:=fun _ : Fin n => volume) (fun i => hF i (σ i))).const_mul _

theorem det_descFactorial_vandermonde (L : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => (L i |>.descFactorial j.val : ℂ)).det =
      (Matrix.vandermonde (fun i => (L i:ℂ))).det := by
  let p (j : Fin n) := descPochhammer ℂ j.val
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (L i:ℂ)) p
    (fun j => descPochhammer_natDegree ℂ j.val) (fun j => monic_descPochhammer ℂ j.val)
  refine Eq.trans ?_ h.symm
  congr 1
  ext i j
  exact (descPochhammer_eval_eq_descFactorial ℂ (L i) j.val).symm

theorem poisson_det_integral (L : Fin n → ℕ) :
    (∫ u : Fin n → ℝ,
      (Matrix.of fun i j : Fin n => poissonRow (L i) (u i)*(poissonPoint (L i) (u i))^j.val).det) =
      (∏ i, (poissonRowMass (L i):ℂ)) * (Matrix.vandermonde (fun i => (L i:ℂ))).det := by
  rw [integral_separate_rows (fun i j u => poissonRow (L i) u * (poissonPoint (L i) u)^j.val)
    (fun i j => poissonMode_integrable _ _)]
  simp_rw [poisson_mode_integral]
  rw [← det_descFactorial_vandermonde]
  exact Matrix.det_mul_column (fun i => (poissonRowMass (L i):ℂ))
    (Matrix.of fun i j : Fin n => (L i |>.descFactorial j.val : ℂ))

def poissonTensor {ι : Type*} [Fintype ι] [LinearOrder ι] (L : ι → ℕ) (u : ι → ℝ) : ℂ :=
  (∏ i, poissonRow (L i) (u i)) *
    (∏ i, ∏ j ∈ univ.filter (fun j => i < j), (poissonPoint (L i) (u i)-poissonPoint (L j) (u j)) /
      ((poissonEta (L i):ℂ)-(poissonEta (L j):ℂ)))

theorem poissonTensor_det (L : Fin n → ℕ) (u : Fin n → ℝ) :
    poissonTensor L u =
      (Matrix.of fun i j : Fin n => poissonRow (L i) (u i)*(poissonPoint (L i) (u i))^j.val).det /
        (Matrix.vandermonde (fun i => (L i:ℂ))).det := by
  let P (i : Fin n) := poissonPoint (L i) (u i)
  have hM : (Matrix.of fun i j : Fin n => poissonRow (L i) (u i)*P i^j.val).det =
      (∏ i, poissonRow (L i) (u i)) * (Matrix.vandermonde P).det :=
    Matrix.det_mul_column _ _
  rw [hM,Matrix.det_vandermonde,Matrix.det_vandermonde]
  unfold poissonTensor P
  have hI (i : Fin n) : univ.filter (fun j => i < j) = Ioi i := by
    ext j
    simp
  simp only [hI]
  rw [mul_div_assoc]
  congr 1
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro j _
  have he : (poissonEta (L i):ℂ)-(poissonEta (L j):ℂ) = (L i:ℂ)-(L j:ℂ) := by simp [poissonEta]
  rw [he,← neg_sub (poissonPoint (L j) (u j)) (poissonPoint (L i) (u i)),
    ← neg_sub (L j:ℂ) (L i:ℂ),neg_div_neg_eq]

theorem integral_poissonTensor_fin (L : Fin n → ℕ) (hL : StrictAnti L) :
    (∫ u : Fin n → ℝ, poissonTensor L u) = ∏ i, (poissonRowMass (L i):ℂ) := by
  simp_rw [poissonTensor_det,div_eq_mul_inv]
  rw [integral_mul_const,poisson_det_integral, mul_assoc, mul_inv_cancel₀, mul_one]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (fun i j h => hL.injective (by exact_mod_cast h))

theorem prod_Ioi_orderIso {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (e : ι ≃o κ) (F : κ → ℂ) (i : ι) :
    ∏ j ∈ univ.filter (fun j => i < j), F (e j) = ∏ j ∈ univ.filter (fun j => e i < j), F j := by
  simp only [prod_filter]
  -- Reindex the upper-triangular pairs through the order isomorphism.
  refine Fintype.prod_equiv e.toEquiv _ _ ?_
  intro j
  change (if i < j then F (e j) else 1) = (if e i < e j then F (e j) else 1)
  simp only [e.lt_iff_lt]

theorem poissonTensor_orderIso {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (e : ι ≃o κ) (L : κ → ℕ) (u : κ → ℝ) :
    poissonTensor (L ∘ e) (u ∘ e) = poissonTensor L u := by
  unfold poissonTensor
  simp only [Function.comp_apply]
  have he := e.toEquiv.prod_comp (fun i : κ => poissonRow (L i) (u i))
  change (∏ i : ι, poissonRow (L (e i)) (u (e i))) = _ at he
  rw [he]
  congr 1
  trans ∏ i : ι, ∏ j ∈ univ.filter (fun j => e i < j), (poissonPoint (L (e i)) (u (e i))-poissonPoint (L j) (u j)) /
    ((poissonEta (L (e i)):ℂ)-(poissonEta (L j):ℂ))
  · apply prod_congr rfl
    intro i _
    exact prod_Ioi_orderIso e (fun j =>
      (poissonPoint (L (e i)) (u (e i))-poissonPoint (L j) (u j)) /
        ((poissonEta (L (e i)):ℂ)-(poissonEta (L j):ℂ))) i
  · exact e.toEquiv.prod_comp (fun i => ∏ j ∈ univ.filter (fun j => i < j),
      (poissonPoint (L i) (u i)-poissonPoint (L j) (u j)) /
        ((poissonEta (L i):ℂ)-(poissonEta (L j):ℂ)))

theorem integral_poissonTensor {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L : ι → ℕ) (hL : StrictAnti L) :
    (∫ u : ι → ℝ, poissonTensor L u) = ∏ i, (poissonRowMass (L i):ℂ) := by
  let o := Fintype.orderIsoFinOfCardEq ι rfl
  have hpres := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) o.toEquiv
  rw [← hpres.integral_comp']
  have he (u : Fin (Fintype.card ι) → ℝ) :
      poissonTensor L ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) o.toEquiv) u) =
        poissonTensor (L ∘ o) u := by
    rw [← poissonTensor_orderIso o L]
    congr 1
    funext i
    exact MeasurableEquiv.piCongrLeft_apply_apply o.toEquiv (β:=fun _ : ι => ℝ) u i
  simp_rw [he]
  rw [integral_poissonTensor_fin _ (hL.comp_strictMono o.strictMono)]
  exact o.toEquiv.prod_comp (fun i => (poissonRowMass (L i):ℂ))

end
end Foulkes.FixedScale.Diagonal
