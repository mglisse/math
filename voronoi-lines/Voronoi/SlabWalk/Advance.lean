import Voronoi.SlabWalk.Layers

/-!
# Counting a single direction class
-/

namespace Voronoi.SlabWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression ForwardFeet PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

theorem forward [Fintype Z] (size : Sized S Z h) (paths : LinearSlice.Paths m)
    (q : Valid T V E L K) (g : Scale c η) (big : 1 ≤ η*K) (p : Short T E η)
    (unit : ‖N‖ = 1) (w : Advance T E η N) (many : required d m h ≤ n) :
    ThinAt V E ((L+1)^2 * PlaneCopies.price d m h) := by
  obtain ⟨t,gap⟩ := layers (b:=PlaneCopies.count d m h) (k:=distance h) many
  exact slabs (seen (q.pick t)) unit paths le_rfl size.bound (separated q g big p unit w t gap)

theorem one [Fintype Z] (size : Sized S Z h) (paths : LinearSlice.Paths m)
    (q : Valid T V E L K) (g : Scale c η) (big : 1 ≤ η*K) (p : Short T E η)
    (many : required d m h ≤ n) (w : ∀ e ∈ E, ∀ i, Large T c e i)
    {A : LocalTilt.Net k η} {u : Fin k} (same : ∀ e ∈ E, ∀ i, A.code (T.R e i false) = u) :
    ThinAt V E ((L+1)^2 * PlaneCopies.price d m h) := by
  rcases E.eq_empty_or_nonempty with j|z
  · simp [j,ThinAt,Log.Cut.Overlap.Thin]
  obtain ⟨_,v,b⟩ := sector q g p ((required_pos d m h).trans_le many) z w same
  exact forward size paths q g big p v b many

end
end Voronoi.SlabWalk
