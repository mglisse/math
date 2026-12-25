import Voronoi.ChangingRanks.Comparison

/-!
# Fixing only the choices for the two cuts at the ends of the overlap
-/

namespace Voronoi.ChangingRanks

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts
open scoped Classical
noncomputable section

variable {α β γ δ ι : Type} {h m k r b : ℕ} {a : Bool}
variable {X : ι → Measure β h} {B : Measure β h} {D : Data α ι h}
variable {v w : α → β} {H : ι → ℝ} {e f : α} {i : ι} {S T E : Finset α}
variable {W U : Finset ι} {p : ι → δ → ℝ}

open Alternation (roles tint tip Drawn)

variable [Fintype γ] [Fintype ι]

def entries (γ : Type) [Fintype γ] := Fintype.card (Bool → γ)
def required (γ : Type) [Fintype γ] (k r : ℕ) :=
  entries γ * (4*FixedOrder.layers k r)

def bill (γ : Type) [Fintype γ] (b k r m : ℕ) :=
  2^b * entries γ * SignWords.expense k r m

theorem crossing (z : Ends X H γ m) (u : Drawn X v w E W (22*r+5) k)
    (s : SimplePair v w E) (cap : 2^h ≤ Towers.tower r)
    (many : required γ k r < W.card)
    (p : ∀ e ∈ E, ∀ i ∈ W, Cross (X i) (v e) (w e)) :
    Thin v w E (bill γ (Fintype.card ι) k r m) := by
  refine Compression.one_color (V:=roles v w) (W:=W)
    (n:=4*FixedOrder.layers k r) (z.id v w) many ?_
  intro F sub U l b j q
  refine SignWords.density (ordered z j q (fun _ x _ y => p _ (sub x) _ (l y))) cap b ?_
  intro T a sz I w c
  obtain ⟨i,t,G,g,d⟩ := u T (a.trans sub) sz I (w.trans l) c
  exact ⟨i,t,Alternation.clear d (restricted s (a.trans sub))
    (fun _ x => p _ (sub (a x)) _ (l (w t))) _⟩

end
end Voronoi.ChangingRanks
