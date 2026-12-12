import Foulkes.FixedScale.Diagonal.Probe

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r}

def atomCoefficient (a : ℕ) (i j : Fin (r+3)) (u v B D : ℝ) (α : InnerWeights (r+3) d) :=
  (u*((α.val i:ℝ)/atomScale r a i)+B)*(v*((α.val j:ℝ)/atomScale r a j)+D)

def boseSum (z : Saddle x n d) (i j : Fin (r+3)) (u v B D q : ℝ) :=
  ∑ α : InnerWeights (r+3) d, atomCoefficient x.a i j u v B D α *
    boseKernel (exp (affineColorLog α z.u z.v)) 1 q

theorem boseSum_unmarked (z : Saddle x n d) {b : ℕ} (hb : d ≤ b)
    (i j : Fin (r+3)) (u v B D q : ℝ) :
    boseSum z i j u v B D q =
      boseMoment z b d (rowPolynomial x.a d i j u v B D) 1 q := by
  rw [boseMoment,← sum_atoms hb]
  simp only [boseSum,rowPolynomial,atomCoord_eval,expAt,logAt,logAtom_atom _ z.u z.v z.eqs.1,
    atomCoefficient]

theorem boseSum_marked (z : Saddle x n d) {b : ℕ} (hb : d-1 ≤ b)
    (i j : Fin (r+3)) (u v B D q : ℝ) (k : Fin (r+1))
    (hz : ∀ α : InnerWeights (r+3) d, α.val k.succ.succ = 0 → atomCoefficient x.a i j u v B D α = 0) :
    boseSum z i j u v B D q =
      exp (z.v k.succ.succ) * boseMoment z b (d-1)
        (rowPolynomial x.a (d-1) i j u v (B+u*atomBump (some k) i) (D+v*atomBump (some k) j))
          (exp (z.v k.succ.succ)) q := by
  rw [boseMoment,← sum_atoms hb]
  simp only [expAt,logAt,logAtom_atom _ z.u z.v z.eqs.1]
  generalize he : d-1 = e at *
  have hd : e+1 = d := by have := z.d_pos; omega
  subst d
  unfold boseSum
  let F (α : InnerWeights (r+3) (e+1)) := atomCoefficient x.a i j u v B D α *
    boseKernel (exp (affineColorLog α z.u z.v)) 1 q
  change ∑ α, F α = _
  have hf : ∑ α, F α =
      ∑ α ∈ univ.filter (fun α : InnerWeights (r+3) (e+1) => 1 ≤ α.val k.succ.succ), F α := by
    symm
    apply sum_subset (subset_univ _)
    intro α _ hα
    have h0 : α.val k.succ.succ = 0 := by simp at hα; omega
    simp [F,hz _ h0]
  rw [hf,← sum_addLetter,mul_sum]
  apply sum_congr rfl
  intro α _
  let f (k : Fin (r+1)) := α.val k.succ.succ
  let m := α.val (Fin.succ 0)
  let p := exp (affineColorLog α z.u z.v)
  let ρ := exp (z.v k.succ.succ)
  have hi := atomCoord_shift (a:=x.a) α i k
  have hj := atomCoord_shift (a:=x.a) α j k
  change atomCoord x.a e f m i + atomBump (some k) i = _ at hi
  change atomCoord x.a e f m j + atomBump (some k) j = _ at hj
  unfold F atomCoefficient
  rw [← hi,← hj,addLetter_log,exp_add,show p*ρ = ρ*p from mul_comm _ _]
  have hK : boseKernel (ρ*p) 1 q = ρ*boseKernel p ρ q := by
    simp only [boseKernel,boseDen,one_mul,mul_div_assoc]
  change (u*(atomCoord x.a e f m i+atomBump (some k) i)+B) *
    (v*(atomCoord x.a e f m j+atomBump (some k) j)+D) *
      boseKernel (ρ*p) 1 q = ρ *
        (rowPolynomial x.a e i j u v (B+u*atomBump (some k) i) (D+v*atomBump (some k) j) f m *
          boseKernel p ρ q)
  rw [hK,rowPolynomial]
  ring

theorem edge_boseSum (z : Saddle x n d) (i j : Fin (r+3)) :
    z.edgeSum i j = (atomScale r x.a i * atomScale r x.a j) *
      boseSum z i j 1 1 0 (atomScale r x.a j)⁻¹ (z.quotientRadius i j) := by
  have ha : 0 < x.a := by have := x.a_ge_two; omega
  have hi := (atomScale_pos ha i).ne'
  have hj := (atomScale_pos ha j).ne'
  rw [Saddle.edgeSum,boseSum,mul_sum]
  apply sum_congr rfl
  intro α _
  rw [Saddle.edgeTerm,ColorMove.occ,atomCoefficient]
  simp only [one_mul,add_zero,binaryDensity,div_div,boseKernel,boseDen]
  field_simp

end
end Foulkes.FixedScale.Diagonal
