import Voronoi.PlaneCuts.Layers
import Voronoi.SignWords.Density
import Voronoi.Alternation.Orders

/-!
# Menus for the four ends of the reference intervals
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

def pull (c : Menu p H γ m) (g : β → δ) :
    Menu (fun i y => p i (g y)) H γ m where
  entry y := c.entry (g y)
  code i y := c.code i (g y)
  value i y := c.value i (g y)
  compare x y := c.compare (g x) (g y)

def neg (c : Menu p H γ m) : Menu (fun i y => -p i y) H γ m where
  entry y j t := -c.entry y j t
  code := c.code
  value i y := congrArg Neg.neg (c.value i y)
  compare x y a b := (c.compare y x b a).congr (fun _ => neg_le_neg_iff.symm)

structure Ends (X : ι → Measure β h) (H : ι → ℝ) (γ : Type) (m : ℕ) where
  ll : Menu (fun i y => ((X i).L y).l) H γ m
  lr : Menu (fun i y => ((X i).L y).r) H γ m
  rl : Menu (fun i y => ((X i).R y).l) H γ m
  rr : Menu (fun i y => ((X i).R y).r) H γ m

def ends (c : Menu D.p H γ m) (A B : β → Four α) :
    Ends (measure D A B) H γ m :=
  ⟨pull c (fun y => (A y).1),pull c (fun y => (A y).2),
    pull c (fun y => (B y).1),pull c (fun y => (B y).2)⟩

end
end Voronoi.ChangingRanks
