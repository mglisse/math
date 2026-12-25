import Voronoi.PinnedRows.Poles
import Voronoi.AngularRows.Graph

/-!
# Reading a series backwards from a fixed late direction
-/

namespace Voronoi.SmallTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

def traced (T : Table S Z n) (l : Fin n) (f : Fin b → Fin n) : Table S Z b :=
  ⟨T.l,T.X l,fun a => T.X (f a)⟩

structure Sizes (K G μ A c : ℝ) : Prop where
  positive : 0 < A
  tiny : 2*μ*K ≤ c
  close : 3 ≤ μ*G
  far : A*K^2 ≤ G
  small : K ≤ c*G
  cap : 2*K^2 ≤ c*G

theorem seen (p : Fan T V E L Y K G) (l : Fin n) (f : Fin b → Fin n) :
    Seen (traced T l f) V E L :=
  ⟨p.copies,fun _ m => p.outer _ m l,fun _ m a => p.outer _ m (f a)⟩

theorem move (p : Fan T V E L Y K G) (h : Sizes K G μ A c) (m : e ∈ E) (lt : i < l) :
    BoxAngles.Move S (T.X l e) (T.X i e) (T.l e).1 (T.l e).2 c := by
  refine ⟨p.outer _ m l,p.outer _ m i,p.positive m lt,?_⟩
  apply le_of_mul_le_mul_left _ p.pg
  exact (p.cap m lt).trans (h.small.trans_eq (mul_comm c G))

end
end Voronoi.SmallTurns
