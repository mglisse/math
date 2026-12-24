import Voronoi.Departure.Route
import Voronoi.Departure.Conflict
import Voronoi.Axial.Alternation

/-!
# Repeated angular observations with a separate anchor on each line
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j h l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A B H K ε δ : ℝ} {X Y O : R3}

def patternFormat := Classical.choice Axial.exists_format
def tolerance := (Axial.settings patternFormat).choose
theorem tuned : Axial.Settings patternFormat tolerance := (Axial.settings patternFormat).choose_spec
def accuracy := tolerance / 1000000

theorem accurate : 0 < accuracy := by unfold accuracy; have := tuned.pos; positivity
theorem tiny : accuracy ≤ tol := by
  have t := tuned.tiny
  unfold accuracy tol
  unfold Axial.tol at t
  linarith only [t]

/-- Data for a list of observations. We use X and width only for the
edges of the graph under consideration. -/
structure Book (ι : Type) (n : ℕ) where
  V : Finset ι
  L : ι → Site R3
  Z : ι → R3
  f : Frame R3
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  X : Fin n → ι → ι → R3
  width : Fin n → ι → ι → ℝ
  route : Route V Z
  η : ℝ
  gain : ℝ → ℝ

namespace Book

variable (B : Book ι n)

def len (a b : ι) := dist (B.Z a) (B.Z b)
def height (a b : ι) := ‖offset (B.L a) (B.L b) (B.Z a)‖
def order := stat B.f B.L B.lo
def range (k : Fin n) := Set.Icc (B.lo k) (B.hi k)

def sub (e : Fin m ↪o Fin n) : Book ι m :=
  ⟨B.V,B.L,B.Z,B.f,B.lo ∘ e,B.hi ∘ e,B.X ∘ e,B.width ∘ e,B.route,B.η,B.gain⟩

def turn : Book ι n :=
  ⟨B.V,Site.rev ∘ B.L,B.Z,B.f.flip,B.lo,B.hi,
    fun k i j => B.X k j i,fun k i j => B.width k j i,B.route,B.η,B.gain⟩

structure Valid : Prop where
  spans : Angular.Spans B.lo B.hi patternFormat.m
  top : ∀ k, B.hi k ≤ 1
  base : ∀ ⦃i⦄, i ∈ B.V → (B.L i).foot (B.Z i) = B.Z i
  same : ∀ ⦃i j⦄, B.route.label i = B.route.label j → B.L i = B.L j
  dir : ∀ ⦃i j⦄, i ∈ B.V → j ∈ B.V →
    B.route.label i ≠ B.route.label j → (B.L i).u ≠ (B.L j).u
  pos : 0 < B.η
  small : B.η ≤ accuracy
  cap : ∀ ⦃i⦄, i ∈ B.V → ‖(B.L i).u-B.f.e‖ ≤ B.η
  tilt : ∀ k, ∀ ⦃i⦄, i ∈ B.V → |inner ℝ (B.L i).u B.f.N| ≤ accuracy*B.lo k
  room : ∀ k, 80000*B.lo k ≤ B.hi k
  growth : Growth B.gain
  allow : ∀ k, ∀ t ∈ B.range k, 1 ≤ B.gain t ∧ B.η * B.gain t ≤ accuracy ∧
    ∀ ⦃i⦄, i ∈ B.V → |inner ℝ (B.L i).u B.f.N| * B.gain t ≤ accuracy*t
  flat : ∀ t, B.gain t = 1 ∨ ∀ ⦃i j⦄, i ∈ B.V → j ∈ B.V → B.len i j ≤ 2*B.height i j

/-- The feet on the winning lines are near their anchors, measured
against a common width that can be much smaller than the angular scale. -/
structure Contact (k : Fin n) (i : ι) (X : R3) (w t x r : ℝ) : Prop where
  ray : Ray B.f (B.L i) X t x r
  narrow : |x| ≤ accuracy*t
  lower : 4*B.lo k ≤ t
  upper : 4*t ≤ B.hi k
  scale : w ≤ accuracy*r*t
  travel : ‖(B.L i).foot X - B.Z i‖ ≤ w*B.gain t/100000000000000000000

structure Visit (k : Fin n) (i j : ι) : Prop where
  pos : 0 < B.width k i j
  size : B.len i j ≤ B.width k i j/1000000000000000000
  left : ∃ t x r, B.Contact k i (B.X k i j) (B.width k i j) t x r
  right : ∃ t x r, B.Contact k j (B.X k i j) (B.width k i j) t x r
  chord : ‖(B.L j).foot (B.X k i j)-(B.L i).foot (B.X k i j)‖ ≤ B.width k i j/100000000000000000000
  tie : (B.L j).score (B.X k i j) = (B.L i).score (B.X k i j)
  strict : ∀ ⦃a⦄, a ∈ B.V →
    B.route.label a ≠ B.route.label i → B.route.label a ≠ B.route.label j →
    (B.L a).score (B.X k i j) < (B.L i).score (B.X k i j)

structure Edge (i j : ι) : Prop where
  first : i ∈ B.V
  last : j ∈ B.V
  pos : 0 < B.len i j
  allowed : B.route.join i j
  visit : ∀ k, B.Visit k i j

structure Up (i j : ι) : Prop extends B.Edge i j where
  le : ∀ k, B.order k i ≤ B.order k j

def motion (i j : ι) (u : ℝ) (k : Fin n) :=
  ∀ t x r, B.Contact k i (B.X k i j) (B.width k i j) t x r →
    Moves (B.L i) (B.Z i) (B.X k i j) (u*B.gain t)

end Book

end
end Voronoi.Departure
