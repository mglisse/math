import Voronoi.StarInputs.Move
import Voronoi.AnchorRows.Series
import Voronoi.ThinCodes.Bound

/-!
# Names that agree at incident graph edges
-/

namespace Voronoi.StarSelect

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {g : Chords.RayGrid}
variable {T' : Table S Z (n+1)} {l₀ : ℕ} {O₀ : β → R3}

/-- The extra labels can depend on both members of a pair. The graph
vertices on either side remember the label on their own side. -/
def Synced {α : Type} (name : α → α → γ) (V : Bool → Z → β) (E : Finset Z)
    (l : Z → α × α) :=
  ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    name (Endpoint.side a (l e)) (Endpoint.side (!a) (l e)) =
      name (Endpoint.side a (l z)) (Endpoint.side (!a) (l z))

theorem Synced.sub {α : Type} {v : α → α → γ} {l : Z → α × α}
    (p : Synced v V E l) (s : F ⊆ E) : Synced v V F l :=
  fun a e h z u => p a e (s h) z (s u)

theorem Synced.swap (p : Synced name V E T.l) : Synced name (flip V) E (swap T).l := by
  intro a e m z u h
  have t := p (!a) _ m _ u h
  cases a <;> exact t

/-- Only one endpoint is held near the anchors. -/
def Pin (T : Table S Z n) (E : Finset Z) (Y : Z → R3) (H : ℝ) :=
  ∀ e ∈ E, ∀ i, Stays T S.d Y H e i false

def Ready (T : Table S Z n) (E : Finset Z) (c B ε : ℝ) :=
  ∀ e ∈ E, ∀ i, Soft.Outer S c B ε (T.X i e) (T.l e).1 (T.l e).2

theorem Pin.pick (p : Pin T E Y H) (s : F ⊆ E) (t : Fin b ↪o Fin n) : Pin (T.pick t) F Y H :=
  fun _ m i j => p _ (s m) (t i) (t j)

theorem Ready.pick (p : Ready T E c B ε) (s : F ⊆ E) (t : Fin b ↪o Fin n) :
    Ready (T.pick t) F c B ε :=
  fun _ m i => p _ (s m) (t i)

end
end Voronoi.StarSelect
