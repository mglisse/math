import Voronoi.Gain.Repeated
import Voronoi.DuoRows.Scale
import Voronoi.RankRows.Test
import Voronoi.ThinCodes.Bound

/-!
# Different scales at the columns with repeated names
-/

namespace Voronoi.GainRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Mast Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {O : Z → R3} {T : Z → ℝ}
variable {name : Finset S.label → ℕ}

structure Rows (s : Scene f) (I : Finset (Finset S.label)) (name : Finset S.label → ℕ)
    (X : Fin n → Z → Finset S.label) (V : Bool → Z → β) (l : Z → S.label × S.label)
    (E : Finset Z) (O : Z → R3) (T : Z → ℝ) (R : ℝ) : Prop where
  names : Names f I name
  clean : Shelter.Clean f
  free : Revisits.Free I (Again f name)
  copies : StarTriples.Bounded V l E 1
  mem : ∀ i, ∀ x ∈ E, X i x ∈ I
  edge : ∀ i, ∀ x ∈ E, f.R.short (X i x) = l x
  same : ∀ i j, ∀ x ∈ E, name (X i x) = name (X j x)
  pos : ∀ x, 0 < T x
  near : ∀ e, ∀ x ∈ E, ∀ y ∈ E, V e x = V e y → ∀ i a, dist (point f a (X i y)) (O x) ≤ T x
  low : ∀ e, ∀ x ∈ E, ∀ y ∈ E, V e x = V e y → ∀ i, R*T x ≤ scaleAt s (X i y)
  grow : ∀ e, ∀ x ∈ E, ∀ y ∈ E, V e x = V e y → ∀ i j, i < j →
    scaleAt s (X i x) < scaleAt s (X j y)

namespace Rows

variable (g : Rows s I name X V l E O T R)
include g

theorem sub (b : W ⊆ E) (t : Fin m ↪o Fin n) : Rows s I name (X ∘ t) V l W O T R :=
  ⟨g.names,g.clean,g.free,g.copies.sub b,fun _ _ h => g.mem _ _ (b h),
    fun _ _ h => g.edge _ _ (b h),fun _ _ _ h => g.same _ _ _ (b h),g.pos,
    fun _ _ m _ a eq i => g.near _ _ (b m) _ (b a) eq (t i),
    fun _ _ m _ a eq i => g.low _ _ (b m) _ (b a) eq (t i),
    fun _ _ m _ a eq _ _ lt => g.grow _ _ (b m) _ (b a) eq _ _ (t.strictMono lt)⟩

theorem member (m : x ∈ E) (i) : X i x ∈ S.M := g.names.sub (g.mem i _ m)
theorem pair (m : x ∈ E) (i j) : f.R.short (X i x) = f.R.short (X j x) :=
  (g.edge i _ m).trans (g.edge j _ m).symm

theorem bands (m : x ∈ E) (lt : i₀ < i₁) : Guard.band S (X i₀ x) < Guard.band S (X i₁ x) :=
  g.names.order g.clean (g.mem _ _ m) (g.mem _ _ m) (g.pair m ..) (g.same _ _ _ m)
    (g.grow false _ m _ m rfl _ _ lt)
    (g.free (g.mem _ _ m) (g.mem _ _ m)) (g.free (g.mem _ _ m) (g.mem _ _ m))

end Rows

end
end Voronoi.GainRows
