import Foulkes.FixedScale.BinaryBernoulliCount
import Mathlib.Algebra.Order.Field.GeomSum

open Foulkes.Finite

namespace Foulkes.FixedScale

theorem geometricProbability_variance_le_size (a q : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, geometricProbability a q j*(1-geometricProbability a q j) ≤ (N : ℝ)/4 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ)/4 :=
      Finset.sum_le_sum fun j _ ↦ by nlinarith only [sq_nonneg (geometricProbability a q j-1/2)]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem geometricProbability_variance_le_geomSum {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hq₁ : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, geometricProbability a q j*(1-geometricProbability a q j) ≤ 2/(1-q) := by
  let w (j : ℕ) := a*q^j
  let f (j : ℕ) := geometricProbability a q j*(1-geometricProbability a q j)
  have hwt (j : ℕ) : 0 < w j := mul_pos ha (pow_pos hq _)
  have hpow (j k : ℕ) : w (j+k) = w j * q^k := by simp only [w, pow_add]; ring
  have hf (j : ℕ) : f j = w j/(1+w j)^2 := by
    have hw' : (1 : ℝ)+w j ≠ 0 := ne_of_gt (by have := hwt j; positivity)
    change w j/(1+w j)*(1-w j/(1+w j)) = _
    field_simp
    ring
  have hf₀ (j : ℕ) : f j ≤ w j := by
    rw [hf, div_le_iff₀ (by have := hwt j; positivity : 0 < (1+w j)^2)]
    nlinarith only [sq_nonneg (w j), mul_nonneg (hwt j).le (sq_nonneg (w j))]
  have hf₁ (j : ℕ) : f j ≤ 1/w j := by
    rw [hf, div_le_div_iff₀ (by have := hwt j; positivity : 0 < (1+w j)^2) (hwt j)]
    nlinarith only [hwt j]
  let S (j : ℕ) : Prop := j = N ∨ w j ≤ 1
  have (j : ℕ) : Decidable (S j) := Classical.propDecidable _
  have hex : ∃ j, S j := ⟨N, Or.inl rfl⟩
  let k := Nat.find hex
  have hk : S k := Nat.find_spec hex
  have hkN : k ≤ N := Nat.find_min' hex (Or.inl rfl)
  have hbefore (j : ℕ) (hj : j < k) : 1 < w j := by
    by_contra! hh
    exact Nat.find_min hex hj (Or.inr hh)
  have hgeom (j : ℕ) : (∑ i ∈ Finset.range j, q^i) ≤ 1/(1-q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq₁), geom_sum_mul_neg]
    linarith only [pow_nonneg hq.le j]
  have hleft : ∑ j ∈ Finset.range k, f j ≤ 1/(1-q) := by
    rw [← Finset.sum_range_reflect f k]
    refine le_trans (Finset.sum_le_sum (fun j hj ↦ ?_)) (hgeom k)
    have hj' := Finset.mem_range.mp hj
    have he : w (k-1-j)*q^j = w (k-1) := by
      rw [← hpow, show k-1-j+j=k-1 by omega]
    have hwlast := hbefore (k-1) (by omega)
    refine (hf₁ (k-1-j)).trans ?_
    apply (div_le_iff₀ (hwt (k-1-j))).2
    rw [mul_comm, he]
    exact hwlast.le
  have hright : ∑ j ∈ Finset.range (N-k), f (k+j) ≤ 1/(1-q) := by
    refine (Finset.sum_le_sum (fun j hj ↦ (hf₀ (k+j)).trans ?_)).trans (hgeom (N-k))
    have hj' := Finset.mem_range.mp hj
    have hk' : k < N := by omega
    have hwk : w k ≤ 1 := hk.resolve_left hk'.ne
    rw [hpow]
    exact mul_le_of_le_one_left (pow_nonneg hq.le j) hwk
  change (∑ j ∈ Finset.range N, f j) ≤ _
  have he : k+(N-k) = N := Nat.add_sub_of_le hkN
  conv_lhs => rw [← he, Finset.sum_range_add]
  linarith only [hleft, hright, show (2 : ℝ)/(1-q) = 1/(1-q)+1/(1-q) by ring]

/-- Uniform outer-arc localization for the genuine binary coefficient
on the geometric contour, with explicit block and variance parameters. -/
theorem geometricComplete_outerArc {q δ c θ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hθ : |θ| ≤ Real.pi)
    {d n L R : ℕ} (hd : 0 < d) (hn : 0 < n) (hL : 2 ≤ L) (hLN : L ≤ d+n)
    (hqL : c ≤ q^L) (hmean₀ : δ*((d+n : ℕ) : ℝ) ≤ (n : ℝ))
    (hmean₁ : (n : ℝ) ≤ (1-δ)*((d+n : ℕ) : ℝ)) (hR : 0 < R)
    (hvar : ((d+n : ℕ) : ℝ)/4 ≤ (R : ℝ)^2/2 ∨
      (q < 1 ∧ 2/(1-q) ≤ (R : ℝ)^2/2)) :
    let η := δ*c^2/(1+δ*c^2)
    ‖geometricComplete ((q : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)) d n‖ ≤
      (2*(2*(R : ℝ)+1))*‖geometricComplete (q : ℂ) d n‖ *
        Real.exp (-(η*(1-η) * ((1 / (36 * Real.pi^2)) * L *
          (min 1 ((L : ℝ)*|θ|))^2))) := by
  dsimp only
  obtain ⟨a,⟨ha,hmean⟩,_⟩ := existsUnique_geometricProbability_mean hq hq₁ hn
    (show n < d+n by omega)
  obtain ⟨off,hoff,hblock⟩ := exists_geometricProbability_block ha hq hq₁ hδ hδ₁ hc
    (show 0 < L by omega) hLN hqL (hmean.symm ▸ hmean₀) (hmean.symm ▸ hmean₁)
  have hvar' : ∑ j ∈ Finset.range (d+n), geometricProbability a q j*(1-geometricProbability a q j) ≤
      (R : ℝ)^2/2 := by
    rcases hvar with h | ⟨h,h'⟩
    · exact (geometricProbability_variance_le_size a q _).trans h
    · exact (geometricProbability_variance_le_geomSum ha hq h _).trans h'
  have hcLower := geometricBernoulliCount_zero_norm_lower ha hq hd hn hR hmean hvar'
  let η := δ*c^2/(1+δ*c^2)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 := (div_le_one (by positivity : 0 < 1+δ*c^2)).2 (by linarith)
  have hmain := geometricComplete_norm_mul_count_le ha hq hη hη₁ hθ hoff hL hblock
  have hle := (mul_le_mul_of_nonneg_left hcLower
    (norm_nonneg (geometricComplete ((q : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)) d n))).trans hmain
  rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2*(2*(R : ℝ)+1))] at hle
  simpa only [mul_comm _ (2*(2*(R : ℝ)+1)), mul_assoc] using hle

theorem binary_completeWeight_eq_geometricComplete {x y : ℂ} (hx : x ≠ 0) (d n : ℕ) :
    completeWeight (complexInnerWeight (d := d) (Fin.cons x (fun _ : Fin 1 ↦ y))) n =
      x^(d*n)*geometricComplete (y/x) d n := by
  rw [← completeWeight_equiv (binaryDegreeEquiv d).symm]
  simp_rw [complexInnerWeight_binaryDegree hx, completeWeight_scale, ← pow_mul]
  rfl

/-- The Gaussian zero-color coefficient has the exterior bound at the
paper's scale, in either the bounded-size or the positive-tilt regime. -/
theorem geometricComplete_outerArc_scale {A B b δ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ {M β θ : ℝ} {d n : ℕ}, 4 ≤ M → 0 ≤ β → β*M ≤ B → |θ| ≤ Real.pi →
        0 < d → 0 < n → M ≤ (d+n : ℕ) →
        δ*((d+n : ℕ) : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (1-δ)*((d+n : ℕ) : ℝ) →
        ((d+n : ℕ) ≤ A*M ∨ b ≤ β*M) →
        ‖geometricComplete ((Real.exp (-β) : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)) d n‖ ≤
          C*Real.sqrt M * ‖geometricComplete (Real.exp (-β) : ℂ) d n‖ *
            Real.exp (-k*M*(min 1 (M*|θ|))^2) := by
  let U := max (A/4) (2*(1+B)/b)
  let c := Real.exp (-B)
  let η := δ*c^2/(1+δ*c^2)
  have hU : 0 < U := (by positivity : 0 < A/4).trans_le (le_max_left _ _)
  have hc : 0 < c := Real.exp_pos _
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η < 1 := (div_lt_one (by positivity : 0 < 1+δ*c^2)).2 (by linarith)
  let k := η*(1-η)/(288*Real.pi^2)
  have hk : 0 < k := div_pos (mul_pos hη (sub_pos.mpr hη₁)) (by positivity)
  refine ⟨4*Real.sqrt (2*U)+6,k,by positivity,hk,?_⟩
  intro M β θ d n hM hβ hβB hθ hd hn hMN hmean₀ hmean₁ hreg
  have hM₀ : 0 < M := by linarith
  let q := Real.exp (-β)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr hβ)
  let L := ⌊M⌋₊
  let R := ⌈Real.sqrt (2*U*M)⌉₊
  have hL₀ : (L : ℝ) ≤ M := Nat.floor_le hM₀.le
  have hL₁ : M/2 ≤ (L : ℝ) := by have := Nat.lt_floor_add_one M; linarith
  have hL : 2 ≤ L := by
    have h : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast h
  have hLN : L ≤ d+n := by exact_mod_cast (hL₀.trans hMN)
  have hqL : c ≤ q^L := by
    dsimp [q,c]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    linarith only [hβB, mul_le_mul_of_nonneg_left hL₀ hβ]
  have hx : 0 < 2*U*M := by positivity
  have hR₀ : Real.sqrt (2*U*M) ≤ (R : ℝ) := Nat.le_ceil _
  have hR : 0 < R := by
    have h : (0 : ℝ) < R := (Real.sqrt_pos.mpr hx).trans_le hR₀
    exact_mod_cast h
  have hRU : U*M ≤ (R : ℝ)^2/2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ (R : ℝ))).2 hR₀
    rw [Real.sq_sqrt hx.le] at h
    linarith
  have hvar : ((d+n : ℕ) : ℝ)/4 ≤ (R : ℝ)^2/2 ∨
      (q < 1 ∧ 2/(1-q) ≤ (R : ℝ)^2/2) := by
    rcases hreg with hsize | htilt
    · left
      have hAM : A*M/4 ≤ U*M := by
        have h := mul_le_mul_of_nonneg_right (le_max_left (A/4) (2*(1+B)/b)) hM₀.le
        linarith
      exact (div_le_div_of_nonneg_right hsize (by norm_num)).trans (hAM.trans hRU)
    · right
      have hβ₀ : 0 < β := by
        by_contra! h
        exact hb.not_ge ((htilt.trans (mul_nonpos_of_nonpos_of_nonneg h hM₀.le)))
      have hq' : q < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.mpr hβ₀)
      refine ⟨hq',?_⟩
      have hrel : β/(1+β) ≤ 1-q := by
        have hqeq : q = 1/(Real.exp β) := by simp [q, Real.exp_neg]
        have hExp : 1+β ≤ Real.exp β := by simpa only [add_comm] using Real.add_one_le_exp β
        have h := one_div_le_one_div_of_le (by positivity : 0 < 1+β) hExp
        rw [← hqeq, le_div_iff₀ (by positivity : 0 < 1+β)] at h
        apply (div_le_iff₀ (by positivity : 0 < 1+β)).2
        linarith only [h]
      have hβ₁ : β ≤ B := by
        have h := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ M) hβ
        linarith
      have hvar' : 2/(1-q) ≤ (2*(1+B)/b)*M := by
        calc
          _ ≤ 2/(β/(1+β)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hrel
          _ = 2*(1+β)/β := by field_simp
          _ ≤ 2*(1+B)/β := by gcongr
          _ ≤ (2*(1+B)/b)*M := by
            have ht : 1/β ≤ M/b := by
              exact (div_le_iff₀ hβ₀).2 (by
                have he : (M/b)*β = M*β/b := by ring
                rw [he]
                exact (le_div_iff₀ hb).2 (by simpa only [one_mul, mul_one, mul_comm] using htilt))
            calc
              _ = 2*(1+B)*(1/β) := by ring
              _ ≤ 2*(1+B)*(M/b) := mul_le_mul_of_nonneg_left ht (by positivity)
              _ = _ := by ring
      exact hvar'.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀.le).trans hRU)
  have houter := geometricComplete_outerArc hq hq₁ hδ hδ₁ hc hθ hd hn hL hLN hqL
    hmean₀ hmean₁ hR hvar
  dsimp only at houter
  have hRbound : 2*(2*(R : ℝ)+1) ≤ (4*Real.sqrt (2*U)+6)*Real.sqrt M := by
    have hRupper : (R : ℝ) < Real.sqrt (2*U*M)+1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg (2*U*M))
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*U)] at hRupper
    have hM' : 1 ≤ Real.sqrt M := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith only [hRupper,hM']
  have hmin : min 1 (M*|θ|)/2 ≤ min 1 ((L : ℝ)*|θ|) := by
    refine le_min ?_ ?_
    · have h : min 1 (M*|θ|) ≤ 1 := min_le_left _ _
      linarith
    · have h := mul_le_mul_of_nonneg_right hL₁ (abs_nonneg θ)
      have hh : min 1 (M*|θ|) ≤ M*|θ| := min_le_right _ _
      linarith only [h,hh]
  have hmin₀ : 0 ≤ min 1 (M*|θ|)/2 := by positivity
  have hs : (min 1 (M*|θ|)/2)^2 ≤ (min 1 ((L : ℝ)*|θ|))^2 :=
    (sq_le_sq₀ hmin₀ (hmin₀.trans hmin)).2 hmin
  have he :
      Real.exp (-(η*(1-η) * ((1 / (36 * Real.pi^2)) * L *
        (min 1 ((L : ℝ)*|θ|))^2))) ≤ Real.exp (-k*M*(min 1 (M*|θ|))^2) := by
    apply Real.exp_le_exp.mpr
    have hprod := mul_le_mul hL₁ hs (sq_nonneg _) (by positivity : 0 ≤ (L : ℝ))
    have hp := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ η*(1-η)*(1/(36*Real.pi^2)) by positivity)
    have heq : η*(1-η)*(1/(36*Real.pi^2))*(M/2*(min 1 (M*|θ|)/2)^2) =
        k*M*(min 1 (M*|θ|))^2 := by dsimp [k]; ring
    linarith only [hp,heq]
  apply houter.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right hRbound (norm_nonneg _)) he
    (Real.exp_pos _).le (by positivity)

noncomputable def binaryHeadOnContour (β θ : ℝ) : Fin 2 → ℂ :=
  Fin.cons ((Real.exp (β/2) : ℂ)*Complex.exp (((θ/2 : ℝ) : ℂ)*Complex.I))
    (fun _ : Fin 1 ↦ (Real.exp (-β/2) : ℂ)*Complex.exp (((-θ/2 : ℝ) : ℂ)*Complex.I))

theorem binaryHeadOnContour_eq_exp (β θ : ℝ) :
    binaryHeadOnContour β θ =
      Fin.cons (Complex.exp (((β : ℂ)+(θ : ℂ)*Complex.I)/2))
        (fun _ : Fin 1 ↦ Complex.exp (-((β : ℂ)+(θ : ℂ)*Complex.I)/2)) := by
  unfold binaryHeadOnContour
  congr 1
  · rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · funext _
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem norm_binary_completeWeight_on_contour (β θ : ℝ) (d n : ℕ) :
    ‖completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β θ)) n‖ =
      (Real.exp (β/2))^(d*n) *
        ‖geometricComplete ((Real.exp (-β) : ℂ)*Complex.exp (((-θ : ℝ) : ℂ)*Complex.I)) d n‖ := by
  let x : ℂ := (Real.exp (β/2) : ℂ)*Complex.exp (((θ/2 : ℝ) : ℂ)*Complex.I)
  let y : ℂ := (Real.exp (-β/2) : ℂ)*Complex.exp (((-θ/2 : ℝ) : ℂ)*Complex.I)
  have hx : x ≠ 0 := mul_ne_zero (by exact_mod_cast Real.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hxy : y/x = (Real.exp (-β) : ℂ)*Complex.exp (((-θ : ℝ) : ℂ)*Complex.I) := by
    dsimp [x,y]
    rw [mul_div_mul_comm, ← Complex.ofReal_div, ← Real.exp_sub, ← Complex.exp_sub]
    rw [show -β/2-β/2 = -β by ring,
      show (((-θ/2 : ℝ) : ℂ)*Complex.I - ((θ/2 : ℝ) : ℂ)*Complex.I) =
        (((-θ : ℝ) : ℂ)*Complex.I) by push_cast; ring]
  have hxn : ‖x‖ = Real.exp (β/2) := by
    dsimp [x]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  change ‖completeWeight (complexInnerWeight (d := d) (Fin.cons x (fun _ : Fin 1 ↦ y))) n‖ = _
  rw [binary_completeWeight_eq_geometricComplete hx, norm_mul, norm_pow, hxn, hxy]

/-- Outer-arc localization for the actual zero-color factors used in
the grouped binary Cauchy expansion. -/
theorem binary_completeWeight_outerArc {A B b δ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ {M β θ : ℝ} {d n : ℕ}, 4 ≤ M → 0 ≤ β → β*M ≤ B → |θ| ≤ Real.pi →
        0 < d → 0 < n → M ≤ (d+n : ℕ) →
        δ*((d+n : ℕ) : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (1-δ)*((d+n : ℕ) : ℝ) →
        ((d+n : ℕ) ≤ A*M ∨ b ≤ β*M) →
        ‖completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β θ)) n‖ ≤
          C*Real.sqrt M * ‖completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β 0)) n‖ *
            Real.exp (-k*M*(min 1 (M*|θ|))^2) := by
  obtain ⟨C,k,hC,hk,h⟩ := geometricComplete_outerArc_scale hA hB hb hδ hδ₁
  refine ⟨C,k,hC,hk,?_⟩
  intro M β θ d n hM hβ hβB hθ hd hn hMN hmean₀ hmean₁ hreg
  rw [norm_binary_completeWeight_on_contour, norm_binary_completeWeight_on_contour]
  simp only [neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have hg := h (β := β) (θ := -θ) hM hβ hβB (by simpa only [abs_neg] using hθ)
    hd hn hMN hmean₀ hmean₁ hreg
  rw [abs_neg] at hg
  refine (mul_le_mul_of_nonneg_left hg (pow_nonneg (Real.exp_pos (β/2)).le (d*n))).trans_eq ?_
  ring

end Foulkes.FixedScale
