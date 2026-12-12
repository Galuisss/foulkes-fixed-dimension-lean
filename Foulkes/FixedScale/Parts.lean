import Foulkes.FixedScale.Increments

namespace Foulkes.FixedScale.Parts
open Finset Foulkes.Finite Foulkes.TailStability MvPolynomial
open scoped Classical
noncomputable section
variable {r : ℕ}

abbrev P (r : ℕ) := MvPolynomial (Fin r) ℤ

def shell (r i : ℕ) : PowerSeries (P r) := completeSeries (innerWeight r i)
def series (r d : ℕ) : PowerSeries (P r) := ∏ i ∈ range (d+1), shell r i
def nonemptyParts (r d : ℕ) : PowerSeries (P r) := ∏ i ∈ range d, shell r (i+1)
def nonSingletons (r d : ℕ) : PowerSeries (P r) := ∏ i ∈ range (d-1), shell r (i+2)

theorem series_coeff (r d n : ℕ) :
    PowerSeries.coeff n (series r d) = firstRowPlethysm r d n := by
  unfold firstRowPlethysm completeWeight completeSeries FirstRowAlphabet series
  rw [Fintype.prod_sigma,← Fin.prod_univ_eq_prod_range (shell r) (d+1)]
  rfl

theorem shell_zero (r : ℕ) : shell r 0 = weightGeom 1 := by
  let z : InnerWeights r 0 := ⟨fun _ => 0, by simp; rfl⟩
  have he : ∀ j : InnerWeights r 0, j = z := by
    intro j
    have h := (mem_piAntidiag.mp j.property).1
    apply Subtype.ext
    funext i
    exact Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_eq h)
  rw [shell,completeSeries,prod_eq_single z]
  · have hz : stripExponent z.val = 0 := by ext i; simp [z]
    rw [innerWeight,hz,monomial_zero',C_1]
  · intro j _ hn; exact (hn (he j)).elim
  · simp

theorem series_no_empty (r d : ℕ) :
    series r d * (1 - PowerSeries.X) = nonemptyParts r d := by
  rw [series, prod_range_succ',shell_zero,mul_assoc]
  have he := weightGeom_mul (1 : P r)
  rw [map_one,one_mul] at he
  rw [he,mul_one]
  rfl

theorem nonempty_count (r d n : ℕ) :
    firstRowPlethysm r d (n+1) - firstRowPlethysm r d n =
    PowerSeries.coeff (n+1) (nonemptyParts r d) := by
  rw [← series_no_empty,mul_sub,mul_one,map_sub,PowerSeries.coeff_succ_mul_X,
    series_coeff,series_coeff]

theorem nonsingleton_layers (r d n : ℕ) (hd : 1 ≤ d) :
    PowerSeries.coeff n (nonemptyParts r d) =
    ∑ j ∈ range (n+1), PowerSeries.coeff j (nonSingletons r d) *
      plethysmWeight r 1 (n-j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [nonemptyParts, prod_range_succ',PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem shell_difference (r d a : ℕ) :
    firstRowPlethysm r (d+1) a - firstRowPlethysm r d a =
      ∑ i ∈ range a, plethysmWeight r (d+1) (i+1) * firstRowPlethysm r d (a-(i+1)) := by
  have he : series r (d+1) = shell r (d+1) * series r d := by
    rw [series,prod_range_succ,mul_comm]; rfl
  rw [← series_coeff,he,PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ',Nat.sub_zero,series_coeff]
  have h0 : PowerSeries.coeff 0 (shell r (d+1)) = 1 := completeWeight_zero _
  simp only [h0,one_mul,add_sub_cancel_right,series_coeff]
  rfl

def read (x : Configuration r) (f : P (r+2)) : ℝ :=
  (((∏ i : Fin (r+2), (1-X i)) * f * stripAlternant (weightStaircase (r+2))).coeff
    (stripExponent (fun i => x.rows i.succ + weightStaircase (r+2) i)) : ℤ)

theorem M_eq (x : Configuration r) (hx : x.Legal) {n d : ℕ}
    (hn : x.a ≤ n) (hd : x.a ≤ d) :
    x.M n d = read x (firstRowPlethysm (r+2) d n) := by
  rw [Configuration.M,schurMultiplicity_firstRow _ (x.trimmed_data hx hn hd).2]
  simp only [Configuration.trimmed_succ,read]

theorem read_sub (x : Configuration r) (f g : P (r+2)) :
    read x (f-g) = read x f - read x g := by
  simp only [read,mul_sub,sub_mul,coeff_sub,Int.cast_sub]

theorem K_layers (x : Configuration r) (hx : x.Legal) (j : ℕ) (hj : x.a ≤ j) :
    x.K j = read x (∑ v ∈ range (j+2), PowerSeries.coeff v (nonSingletons (r+2) x.a) *
      plethysmWeight (r+2) 1 (j+1-v)) := by
  rw [Configuration.K,M_eq x hx (by omega) le_rfl,M_eq x hx hj le_rfl,← read_sub,
    nonempty_count,nonsingleton_layers _ _ _ (by have := x.a_ge_two; omega)]

theorem T_shells (x : Configuration r) (hx : x.Legal) (j : ℕ) (hj : x.a ≤ j) :
    x.T j = read x (∑ i ∈ range x.a, plethysmWeight (r+2) (j+1) (i+1) *
      firstRowPlethysm (r+2) j (x.a-(i+1))) := by
  rw [Configuration.T,M_eq x hx le_rfl (by omega),M_eq x hx le_rfl hj,← read_sub,shell_difference]

end
end Foulkes.FixedScale.Parts
