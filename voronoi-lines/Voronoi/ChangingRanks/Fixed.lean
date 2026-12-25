import Voronoi.ChangingRanks.Indices

/-!
# Swapping the two sides and reversing the order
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

def price (γ : Type) [Fintype γ] (b k r m : ℕ) := 1 + bill γ b k r m

def demand (γ : Type) [Fintype γ] (k r : ℕ) := Fintype.card Shape * (required γ k r + k) + k

def expense (γ : Type) [Fintype γ] (b k r m : ℕ) := 2^b * Fintype.card Shape * price γ b k r m

theorem at_shape (c : Ends X H γ m) (cap : 2^h ≤ Towers.tower r)
    (u : Drawn X v w E W (22*r+5) k) (s : SimplePair v w E)
    (many : required γ k r + k < W.card) (type : Shape)
    (z : ∀ e ∈ E, ∀ i ∈ W, ∃ g, shape (X i) (v e) (w e) g type) :
    Thin v w E (price γ (Fintype.card ι) k r m) := by
  have t : k < W.card := by omega
  have a : required γ k r < W.card := by omega
  have l : 1 ≤ price γ (Fintype.card ι) k r m := Nat.le_add_right ..
  have b : bill γ (Fintype.card ι) k r m ≤ price γ (Fintype.card ι) k r m := Nat.le_add_left ..
  rcases type with (_|_)|⟨(_|_),(_|_)⟩
  · exact (u.within s (by omega) t (fun e m i n => (z e m i n).choose_spec)).mono l
  · exact ((u.swap.within s.flip (by omega) t (fun e m i n => (z e m i n).choose_spec)).mono l).flip
  · apply Thin.mono (crossing c u s cap a ?_) b
    exact fun e m i n => (z e m i n).choose_spec.1
  · apply Thin.mono (crossing c.rev u.reflect s cap a ?_) b
    exact fun e m i n => (z e m i n).choose_spec.1
  · apply Thin.flip
    apply Thin.mono (crossing c.swap u.swap s.flip cap a ?_) b
    exact fun e m i n => (z e m i n).choose_spec.1
  · apply Thin.flip
    apply Thin.mono (crossing c.swap.rev u.swap.reflect s.flip cap a ?_) b
    exact fun e m i n => (z e m i n).choose_spec.1

end
end Voronoi.ChangingRanks
