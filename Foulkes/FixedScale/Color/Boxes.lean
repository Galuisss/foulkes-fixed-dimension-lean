import Foulkes.FixedScale.Color.Mesh
import Foulkes.FixedScale.LargeBox.Inversion

namespace Foulkes.FixedScale.Color
open Real Finset Foulkes.Finite
noncomputable section
variable {a b r d : ℕ} {q θ δ : ℝ}

def box (r b : ℕ) := Fintype.piFinset (fun _ : Fin r => range (b+1))
def size (f : Fin r → ℕ) := ∑ i, f i
def parameter (q : ℝ) (v : Fin (r+2) → ℝ) (f : Fin r → ℕ) :=
  q + ∑ i, (f i:ℝ)*v i.succ.succ
def tilt (v : Fin (r+2) → ℝ) := -v (Fin.succ (0:Fin (r+1)))

theorem zero_mem : (0 : Fin r → ℕ) ∈ box r b := by simp [box,Fintype.mem_piFinset]
@[simp] theorem size_zero : size (0 : Fin r → ℕ) = 0 := by simp [size]
@[simp] theorem parameter_zero (v : Fin (r+2) → ℝ) : parameter q v 0 = q := by simp [parameter]

def table (r b d : ℕ) := (box r b).sigma (fun f => range (d+1-size f))

def atom (y : Σ _ : Fin r → ℕ, ℕ) (hy : y ∈ table r b d) : InnerWeights (r+2) d :=
  ⟨Fin.cons (d-(y.snd+size y.fst)) (Fin.cons y.snd y.fst), by
    have ht := mem_range.mp (mem_sigma.mp hy).2
    refine mem_piAntidiag.mpr ⟨?_,by simp⟩
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    change d-(y.snd+size y.fst)+(y.snd+size y.fst) = d
    omega⟩

theorem color_sum (hd : d ≤ b) (v : Fin (r+2) → ℝ) (hv : v 0 = 0)
    (q : ℝ) (F : ℝ → ℝ) :
    ∑ α : InnerWeights (r+2) d, F (affineColorLog α q v) =
      ∑ f ∈ box r b, ∑ j ∈ range (d+1-size f), F (parameter q v f - tilt v * j) := by
  rw [sum_sigma']
  symm
  refine sum_bij (atom (r:=r) (b:=b) (d:=d)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro y hy z hz he
    have ht := congrArg (fun α : InnerWeights (r+2) d => fun i : Fin r => α.val i.succ.succ) he
    have hj := congrArg (fun α : InnerWeights (r+2) d => α.val (Fin.succ 0)) he
    exact Sigma.ext ht (heq_of_eq hj)
  · intro α _
    let f := fun i : Fin r => α.val i.succ.succ
    let j := α.val (Fin.succ 0)
    have hs : α.val 0 + (j + size f) = d := by
      have h := (mem_piAntidiag.mp α.property).1
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
      exact h
    have hy : (⟨f,j⟩ : Σ _ : Fin r → ℕ, ℕ) ∈ table r b d := by
      refine mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_range.mpr ?_⟩
      · intro i
        have hi : f i ≤ size f := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
        exact mem_range.mpr (show f i < b+1 by omega)
      · change j < d+1-size f
        omega
    refine ⟨⟨f,j⟩,hy,Subtype.ext ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => change d-(j+size f) = α.val 0; omega
    | succ i => cases i using Fin.cases <;> rfl
  · intro y hy
    apply congrArg F
    unfold affineColorLog tilt parameter
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,hv,mul_zero,zero_add]
    change q + _ - -v (Fin.succ 0) * (y.snd:ℝ) =
      q + ((y.snd:ℝ)*v (Fin.succ 0) + ∑ i, (y.fst i:ℝ)*v i.succ.succ)
    ring

theorem pressure_sum (hd : d ≤ b) (v : Fin (r+2) → ℝ) (hv : v 0 = 0) (q : ℝ) :
    discretePressure (fun i => exp (v i)) d (exp q) =
      ∑ f ∈ box r b, mesh d (size f) (parameter q v f) (tilt v) := by
  rw [discretePressure,LargeBox.sum_weight_eq (f:=fun z => -log (1-exp q*z))]
  have h := color_sum hd v hv q binaryPotential
  simp only [binaryPotential,LargeBox.exp_weight] at h
  exact h

end
end Foulkes.FixedScale.Color
