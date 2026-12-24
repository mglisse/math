import Voronoi.Departure.Book
import Voronoi.Axial.Statistic

/-!
# An open test at a fixed origin
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

def side (f : Frame R3) (O X : R3) := inner ℝ (X-O) f.T
def depth (f : Frame R3) (O X : R3) := inner ℝ (X-O) f.N

/-- All the inequalities are strict so we can perturb only this
local test, leaving every comparison of stations on the original marks. -/
structure Ray (f : Frame R3) (A B : ℝ) (O X : R3) : Prop where
  pos : 0 < depth f O X
  lo : A * depth f O X < side f O X
  hi : side f O X < B * depth f O X
  axial : |inner ℝ (X-O) f.e| < side f O X

def limit (f : Frame R3) (O X : R3) := 1000*tolerance*side f O X

def Fits (f : Frame R3) (O X : R3) (i : Site R3) :=
  ‖i.foot O-O‖ < limit f O X

structure View (f : Frame R3) (A B : ℝ) (O X : R3) (u v w : Site R3) : Prop where
  ray : Ray f A B O X
  first : Fits f O X u
  second : Fits f O X v
  middle : Fits f O X w

theorem View.swap (y : View f A B O X u v w) : View f A B O X v u w :=
  ⟨y.ray,y.second,y.first,y.middle⟩

theorem Ray.slope (y : Ray f A B O X) :
    side f O X / depth f O X ∈ Set.Ioo A B :=
  ⟨(lt_div_iff₀ y.pos).mpr y.lo,(div_lt_iff₀ y.pos).mpr y.hi⟩

theorem Ray.unique (y : Ray f (l p) (z p) O X) (x : Ray f (l q) (z q) O X)
    (b : Axial.Windows patternFormat l z) : p = q := by
  rcases lt_trichotomy p q with h|h|h
  · have g := b.gap h
    linarith only [x.slope.1,y.slope.2,g,b.pos p,b.room p]
  · exact h
  have g := b.gap h
  linarith only [y.slope.1,x.slope.2,g,b.pos q,b.room q]

end
end Voronoi.Arena
