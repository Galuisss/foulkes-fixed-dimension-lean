import Foulkes.MarkedBinary.WronskianMatrix
import Foulkes.MarkedBinary.TensorAlternatingBound

namespace Foulkes.MarkedBinary

open Module Matrix
open scoped Classical
noncomputable section

variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Put output, input, and the kernel line in homological degrees 0, 1,
and 2, respectively. -/
abbrev ThreeTermSpace (K U V : Type) := V × U × K

namespace ThreeTermSpace

def parity : Module.End K (ThreeTermSpace K U V) where
  toFun x := (x.1,-x.2.1,x.2.2)
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp

def differential (A : K →ₗ[K] U) (J : U →ₗ[K] V) : Module.End K (ThreeTermSpace K U V) where
  toFun x := (J x.2.1,A x.2.2,0)
  map_add' x y := by simp
  map_smul' c x := by
    change (J (c • x.2.1),A (c • x.2.2),(0:K)) = _
    simp only [Prod.smul_mk,map_smul,smul_zero,RingHom.id_apply]

def reverse (L : U →ₗ[K] K) (H : V →ₗ[K] U) : Module.End K (ThreeTermSpace K U V) where
  toFun x := (0,H x.1,L x.2.1)
  map_add' x y := by simp
  map_smul' c x := by simp

def projection (J : U →ₗ[K] V) (H : V →ₗ[K] U) : Module.End K (ThreeTermSpace K U V) where
  toFun x := (x.1-J (H x.1),0,0)
  map_add' x y := by simp [sub_add_sub_comm]
  map_smul' c x := by simp [smul_sub]

theorem parity_involution (x : ThreeTermSpace K U V) : parity (parity x) = x := by
  rcases x with ⟨v,u,c⟩
  change (v,-(-u),c) = _
  simp

theorem differential_odd (A : K →ₗ[K] U) (J : U →ₗ[K] V) (x : ThreeTermSpace K U V) :
    differential A J (parity x) = -parity (differential A J x) := by
  rcases x with ⟨v,u,c⟩
  change (J (-u),A c,(0:K)) = (-J u,-(-A c),-(0:K))
  simp

theorem reverse_odd (L : U →ₗ[K] K) (H : V →ₗ[K] U) (x : ThreeTermSpace K U V) :
    reverse L H (parity x) = -parity (reverse L H x) := by
  rcases x with ⟨v,u,c⟩
  change ((0:V),H v,L (-u)) = (-(0:V),-(-H v),-L u)
  simp

theorem differential_squared_zero (A : K →ₗ[K] U) (J : U →ₗ[K] V)
    (hA : ∀ c, J (A c) = 0) (x : ThreeTermSpace K U V) :
    differential A J (differential A J x) = 0 := by
  rcases x with ⟨v,u,c⟩
  change (J (A c),A 0,(0:K)) = 0
  simp [hA]

theorem projection_idempotent (A : K →ₗ[K] U) (J : U →ₗ[K] V) (L : U →ₗ[K] K) (H : V →ₗ[K] U)
    (hA : ∀ c, J (A c) = 0) (hH : ∀ u, H (J u) + A (L u) = u)
    (x : ThreeTermSpace K U V) :
    projection J H (projection J H x) = projection J H x := by
  have h (v : V) : J (H (J (H v))) = J (H v) := by
    have he := congrArg J (hH (H v))
    simpa [hA] using he
  rcases x with ⟨v,u,c⟩
  change (v-J (H v)-J (H (v-J (H v))),(0:U),(0:K)) = (v-J (H v),0,0)
  simp [h]

theorem differential_reverse (A : K →ₗ[K] U) (J : U →ₗ[K] V) (L : U →ₗ[K] K) (H : V →ₗ[K] U)
    (hL : ∀ c, L (A c) = c) (hH : ∀ u, H (J u) + A (L u) = u) :
    (differential A J).comp (reverse L H) + (reverse L H).comp (differential A J) =
      LinearMap.id - projection J H := by
  apply LinearMap.ext
  rintro ⟨v,u,c⟩
  change (J (H v), A (L u), (0:K)) + ((0:V),H (J u),L (A c)) =
    (v,u,c) - (v-J (H v),(0:U),(0:K))
  simpa [hL,add_comm] using hH u

end ThreeTermSpace

/-- A linear differential with a one-dimensional kernel admits the
splitting required by the graded tensor homotopy. -/
theorem exists_threeTerm_splitting {S : Type} [AddCommGroup S] [Module K S]
    (A : S →ₗ[K] U) (J : U →ₗ[K] V)
    (hA : Function.Injective A) (hJ : LinearMap.ker J = LinearMap.range A) :
    ∃ L : U →ₗ[K] S, ∃ H : V →ₗ[K] U,
      (∀ c, L (A c) = c) ∧ (∀ u, H (J u) + A (L u) = u) := by
  obtain ⟨L,hL⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  have hL' (c : S) : L (A c) = c := DFunLike.congr_fun hL c
  let T := LinearMap.ker L
  let J' := J.comp T.subtype
  have hJ' : LinearMap.ker J' = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hu' : (u : U) ∈ LinearMap.range A := hJ ▸ (LinearMap.mem_ker.mpr hu)
    obtain ⟨c,hc⟩ := hu'
    have h : c = 0 := by
      rw [← hL' c,hc]
      exact u.property
    apply Subtype.ext
    simp [← hc,h]
  obtain ⟨H,hH⟩ := J'.exists_leftInverse_of_injective hJ'
  refine ⟨L,T.subtype.comp H,hL',?_⟩
  intro u
  let z : T := ⟨u-A (L u),by simp [T,hL']⟩
  have hz : J (A (L u)) = 0 := LinearMap.mem_ker.mp (hJ.symm ▸
    LinearMap.mem_range_self A (L u))
  have hJz : J' z = J u := by simp [J',z,hz]
  have hHz : H (J' z) = z := DFunLike.congr_fun hH z
  change (H (J u) : U) + A (L u) = u
  rw [← hJz,hHz]
  change u-A (L u)+A (L u) = u
  abel

/-- The first map of the Wronskian complex inserts a scalar multiple of
the coefficients of the binary form. -/
def coefficientLine {b : ℕ} (x : Fin (b+1) → K) : K →ₗ[K] (Fin (b+1) → K) where
  toFun c := c • x
  map_add' c d := add_smul c d x
  map_smul' c d := mul_smul c d x

variable [CharZero K]

theorem wronskian_threeTerm_split {b : ℕ} (x : Fin (b+1) → K) (hx : x ≠ 0) :
    ∃ L : (Fin (b+1) → K) →ₗ[K] K,
      ∃ H : (Fin (2*b-1) → K) →ₗ[K] (Fin (b+1) → K),
        (∀ c, L (coefficientLine x c) = c) ∧
        (∀ u, H ((wronskianMatrix x).toLin' u) + coefficientLine x (L u) = u) := by
  apply exists_threeTerm_splitting
  · intro c d h
    have he : (c-d) • x = 0 := by
      change c • x = d • x at h
      rw [sub_smul,h,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hx)
  · ext u
    change (wronskianMatrix x *ᵥ u = 0) ↔ ∃ c : K, c • x = u
    rw [wronskianMatrix_mulVec_eq_zero_iff hx]
    exact exists_congr (fun _ => eq_comm)

end
end Foulkes.MarkedBinary
