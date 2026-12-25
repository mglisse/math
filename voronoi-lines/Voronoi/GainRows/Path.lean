import Voronoi.GainRows.Data

/-!
# Clearing the ball of an incident column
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

namespace Rows

variable (g : Rows s I name X V l E O T R)
include g

theorem path (t : DuoRows.Scale p H R k) (m : x ∈ E) : Gain.Path s (T x) (fun i => X i x) := by
  refine ⟨g.member m,fun i => (le_mul_of_one_le_left (g.pos x).le
    (by linarith only [t.large])).trans (g.low false _ m _ m rfl i),?_⟩
  intro i j h
  have v₀ := g.names.jump s (g.mem i _ m) (g.mem j _ m) (g.pair m ..) (g.same _ _ _ m) (g.bands m h)
  apply le_trans _ (Mast.upper s (g.member m j) (g.names.small _ (g.mem _ _ m)))
  linarith only [v₀,f.pt (g.member m i)]

theorem locate (t : DuoRows.Scale p H R k) (m : x ∈ E) (a : y ∈ E)
    (eq : V e x = V e y) (i) : Duo.Located f (O x) (T x) (X i y) :=
  t.locate (g.member a i) (g.pos x)
    ((g.low _ _ m _ a eq i).trans (s.travel (g.member a i)).2) (g.near _ _ m _ a eq i)

theorem advance (t : DuoRows.Scale p H R k) (m : x ∈ E) (a : y ∈ E)
    (eq : V e x = V e y) (lt : i₀ < i₁) : Duo.Advance s (T x) (X i₀ y) (X i₁ y) := by
  have d₀ := g.bands a lt
  have r : S.r (X i₀ y) ≤ S.r (X i₁ y) := by
    linarith only [Dial.band f (g.member a _) (g.member a _) d₀,S.positive_r _ (g.member a i₀)]
  have l₀ := Compass.enough s (g.member a _) (g.pair a i₀ i₁) r (s.travel (g.member a _)).2
    (g.names.turn s (g.mem _ _ a) (g.mem _ _ a) (g.pair a ..) (g.same _ _ _ a) d₀)
  exact ⟨g.pair a ..,l₀.turn,fun o => by
    rw [mul_assoc]
    exact t.angular (g.pos x) (g.low _ _ m _ a eq i₀) (l₀.last o)⟩

end Rows

end
end Voronoi.GainRows
