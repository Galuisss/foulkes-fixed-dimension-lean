import Foulkes.FixedScale.BinaryFirstColorPieri

open scoped BigOperators Classical
open Foulkes.Finite MvPolynomial

namespace Foulkes.FixedScale

open Parts Plethysm

def binaryUpdateFirstCounts {K : ℕ} (hK : 0 < K) (m : Fin K → ℕ) (p : ℕ) : Fin K → ℕ :=
  Function.update m ⟨0,hK⟩ (m ⟨0,hK⟩+p)

def binaryUpdateFirstShapes {K : ℕ} (hK : 0 < K) (rows : BinarySmallShapes K) (σ : Fin K → ℕ) :
    BinarySmallShapes K := Function.update rows ⟨0,hK⟩ σ

private theorem binaryUpdateFirstCounts_sum_mul {K : ℕ} (hK : 0 < K) (m w : Fin K → ℕ) (p : ℕ) :
    (∑ v, w v*binaryUpdateFirstCounts hK m p v) = (∑ v, w v*m v)+w ⟨0,hK⟩*p := by
  let v₀ : Fin K := ⟨0,hK⟩
  have he (v : Fin K) : w v*binaryUpdateFirstCounts hK m p v =
      w v*m v + if v = v₀ then w v₀*p else 0 := by
    unfold binaryUpdateFirstCounts
    by_cases hv : v = v₀
    · subst v
      rw [Function.update_self,ite_eq_left rfl,Nat.mul_add]
    · rw [Function.update_of_ne hv,ite_eq_right hv,add_zero]
  simp_rw [he,Finset.sum_add_distrib]
  congr 1
  simp [v₀]

theorem binaryUpdateFirstCounts_total {K : ℕ} (hK : 0 < K) (m : Fin K → ℕ) (p : ℕ) :
    (∑ v, binaryUpdateFirstCounts hK m p v) = (∑ v, m v)+p := by
  simpa only [one_mul] using binaryUpdateFirstCounts_sum_mul hK m (fun _ ↦ 1) p

/-- Assigning the cross-Weyl boxes to the first positive color gives
an actual principal count-and-shape group. -/
theorem binaryUpdateFirst_mem {K i j : ℕ} (hK : 0 < K) {m : Fin K → ℕ}
    (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {σ : Fin K → ℕ}
    (hσ : σ ∈ binaryPartitionSet K (m ⟨0,hK⟩+i+j)) :
    binaryUpdateFirstCounts hK m (i+j) ∈ binarySmallCountSet K 0 0 ∧
      binaryUpdateFirstShapes hK rows σ ∈ binarySmallShapeSet (binaryUpdateFirstCounts hK m (i+j)) := by
  let v₀ : Fin K := ⟨0,hK⟩
  have hw := (Finset.mem_filter.mp hm).2
  have hw' : binaryWeightedCounts (binaryUpdateFirstCounts hK m (i+j)) = K := by
    unfold binaryWeightedCounts at hw ⊢
    rw [binaryUpdateFirstCounts_sum_mul hK m (fun v ↦ v.val+1)]
    simpa only [Fin.val_mk,zero_add,one_mul,Nat.add_assoc] using hw
  have hM (v : Fin K) : binaryUpdateFirstCounts hK m (i+j) v ≤ K := by
    unfold binaryWeightedCounts at hw'
    have h1 : (v.val+1)*binaryUpdateFirstCounts hK m (i+j) v ≤ K :=
      (Finset.single_le_sum (f := fun v ↦ (v.val+1)*binaryUpdateFirstCounts hK m (i+j) v)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans_eq hw'
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h1
  refine ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun v ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hM v))),
    by simpa only [Nat.add_zero] using hw'⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro v
  by_cases hv : v = v₀
  · subst v
    unfold binaryUpdateFirstShapes binaryUpdateFirstCounts
    rw [Function.update_self,Function.update_self]
    simpa only [Nat.add_assoc] using hσ
  · unfold binaryUpdateFirstShapes binaryUpdateFirstCounts
    rw [Function.update_of_ne hv,Function.update_of_ne hv]
    exact Fintype.mem_piFinset.mp hrows v

/-- The genuine cross-Weyl tail coefficient is the sum of genuine
principal coefficients over the two vertical-strip endpoints. -/
theorem binaryCommonTailCoefficientInt_eq_two_vertical_strips {r K i j : ℕ} (hK : 0 < K)
    (tail : Fin r → ℕ) {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m) :
    binaryCommonTailCoefficientInt tail i j rows =
      ∑ τ ∈ binaryPartitionSet K (m ⟨0,hK⟩+j), ∑ σ ∈ binaryPartitionSet K (m ⟨0,hK⟩+j+i),
      if Vertical τ (rows ⟨0,hK⟩) j ∧ Vertical σ τ i then
        binaryCommonTailCoefficientInt tail 0 0 (binaryUpdateFirstShapes hK rows σ) else 0 := by
  let v₀ : Fin K := ⟨0,hK⟩
  let n := m v₀
  let E (k : ℕ) := esymm (Fin r) ℤ k
  let G (σ : Fin K → ℕ) := binaryFirstColorSchur r σ
  let P (v : Fin K) := rectangularCauchyCoefficient (innerWeight r (v.val+1)) (binaryShiftedPartition (rows v))
  let H := ∏ v ∈ (Finset.univ : Finset (Fin K)).erase v₀, P v
  let Δ := stripAlternant (weightStaircase r)
  let L := stripExponent (binaryShiftedPartition tail)
  have hnρ := binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v₀)
  have hK' : n+j+i ≤ K := by
    have hw := (Finset.mem_filter.mp hm).2
    have h0 : n ≤ binaryWeightedCounts m := by
      unfold n binaryWeightedCounts
      exact (by simpa only [v₀,Fin.val_mk,zero_add,one_mul] using
        Finset.single_le_sum (f := fun v : Fin K ↦ (v.val+1)*m v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀))
    omega
  have hA : E i*E j*G (rows v₀) =
      ∑ τ ∈ binaryPartitionSet K (n+j), ∑ σ ∈ binaryPartitionSet K (n+j+i),
        if Vertical τ (rows v₀) j ∧ Vertical σ τ i then G σ else 0 := by
    rw [mul_assoc,binaryFirstColorSchur_pieri (rows v₀) hnρ.2 hnρ.1 (by omega),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    by_cases hV : Vertical τ (rows v₀) j
    · simp only [hV,ite_true,true_and]
      have hτ' := binaryPartitionSet_mem_iff.mp hτ
      exact binaryFirstColorSchur_pieri τ hτ'.2 hτ'.1 hK'
    · simp [hV]
  have hHead : (∏ v : Fin K, P v) = G (rows v₀)*H := by
    change (∏ v : Fin K, P v) = P v₀*(∏ v ∈ Finset.univ.erase v₀, P v)
    exact (Finset.mul_prod_erase _ P (Finset.mem_univ v₀)).symm
  have hReplace (σ : Fin K → ℕ) : binaryCommonTailCoefficientInt tail 0 0 (binaryUpdateFirstShapes hK rows σ) =
      (Δ*(G σ*H)).coeff L := by
    let Pσ (v : Fin K) := rectangularCauchyCoefficient (innerWeight r (v.val+1))
      (binaryShiftedPartition (binaryUpdateFirstShapes hK rows σ v))
    have hPσ : Pσ v₀ = G σ := by
      unfold Pσ binaryUpdateFirstShapes
      rw [Function.update_self]
      rfl
    unfold binaryCommonTailCoefficientInt
    simp only [esymm_zero,mul_one]
    change (Δ*(∏ v : Fin K, Pσ v)).coeff L = _
    have hprod : (∏ v ∈ Finset.univ.erase v₀, Pσ v) = H := by
      refine Finset.prod_congr rfl (fun v hv ↦ ?_)
      have hne : v ≠ (⟨0,hK⟩ : Fin K) := Finset.ne_of_mem_erase hv
      simp only [Pσ,binaryUpdateFirstShapes,Function.update_of_ne hne,P]
    rw [← Finset.mul_prod_erase _ Pσ (Finset.mem_univ v₀),hPσ,hprod]
  change (Δ*E i*E j*(∏ v : Fin K, P v)).coeff L = _
  rw [hHead,show Δ*E i*E j*(G (rows v₀)*H) = (E i*E j*G (rows v₀))*(Δ*H) by ring,hA]
  simp_rw [Finset.sum_mul,coeff_sum]
  refine Finset.sum_congr rfl (fun τ _ ↦ Finset.sum_congr rfl (fun σ _ ↦ ?_))
  split_ifs
  · rw [hReplace]
    rw [show G σ*(Δ*H) = Δ*(G σ*H) by ring]
  · simp

end Foulkes.FixedScale
