import Foulkes.FixedScale.Parts
import Foulkes.FixedScale.GainComparison

open Filter Topology
namespace Foulkes.FixedScale.Parts
open Foulkes.Finite Finset MvPolynomial
noncomputable section
variable {r : ℕ}

/-- All nonsingleton parts up to the total degree needed for extraction. -/
def E (t N : ℕ) : P t :=
  ∑ v ∈ range (N+1), PowerSeries.coeff v (nonSingletons t N)

def shiftTerm (x : Configuration r) (d : ℕ) (ν : Fin (r+1) → ℕ) : ℝ :=
  let δ := weightStaircase (r+1)
  let D := rename Fin.succ (stripAlternant δ)
  ((E (r+2) x.tailSize * D).coeff (stripExponent (Fin.cons d (fun i => ν i + δ i))) : ℤ)

def commonTerm (x : Configuration r) (j : ℕ) :=
  shiftTerm x (x.second-(j+1)) (fun i => x.rows i.succ.succ)

def layer (x : Configuration r) (v : ℕ) (ρ : Fin (r+2) → ℕ) : ℝ :=
  let δ := weightStaircase (r+2)
  let P := PowerSeries.coeff v (nonSingletons (r+2) x.a)
  (((∏ i : Fin (r+2), (1-X i)) * P * stripAlternant δ).coeff
    (stripExponent (fun i => ρ i + δ i)) : ℤ)

def targetLayers (x : Configuration r) (j : ℕ) :=
  read x (∑ v ∈ range (j+2), PowerSeries.coeff v (nonSingletons (r+2) x.a) *
      plethysmWeight (r+2) 1 (j+1-v))

def sourceShells (x : Configuration r) (j : ℕ) :=
  read x (∑ i ∈ range x.a, plethysmWeight (r+2) (j+1) (i+1) *
      Foulkes.TailStability.firstRowPlethysm (r+2) j (x.a-(i+1)))

structure Horizontal {t : ℕ} (μ ρ : Fin (t+1) → ℕ) (k : ℕ) : Prop where
  sorted : Antitone ρ
  below : ∀ i, ρ i ≤ μ i
  interlaces : ∀ i : Fin t, μ i.succ ≤ ρ i.castSucc
  size : (∑ i, ρ i) + k = ∑ i, μ i

end
end Foulkes.FixedScale.Parts
