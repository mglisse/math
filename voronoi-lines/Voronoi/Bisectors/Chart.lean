import Voronoi.Bisectors.Station

/-!
# Parametrizing the saddle, including the case of parallel lines
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

structure Chart (a b : Site R3) (C : Sheet) : Prop where
  tie : ∀ t z, a.score (C.point t z) = b.score (C.point t z)
  inj : ∀ t z u v, C.point t z = C.point u v → t = u ∧ z = v

def On (a b : Site R3) (C : Sheet) (X : R3) :=
  ∃ t z, C.point t z = X ∧ ∀ k, Strong a b k X → Retained ⟨C,a,k⟩ t

def Cover (a b : Site R3) :=
  ∃ D : Finset Sheet, D.card ≤ 2 ∧ (∀ C ∈ D, Chart a b C) ∧
    ∀ X, a.score X = b.score X → ∃ C ∈ D, On a b C X

def saddle (f : Frame R3) (O : R3) (m r : ℝ) : Sheet :=
  ⟨O,f.N,f.T,(-m/r) • f.e⟩

theorem saddle_eq (f : Frame R3) (O : R3) (m r t z : ℝ) :
    (saddle f O m r).point t z = point f O t z (-m/r*t*z) := by
  unfold saddle Sheet.point Sheet.velocity point
  dsimp only
  module

theorem saddle_chart (g : Data a b O f s d r) (p : r ≠ 0) :
    Chart a b (saddle f O (rate s d) r) := by
  constructor
  · intro t z
    rw [g.equation,saddle_eq,coordinate_w,coordinate_u,coordinate_v]
    field_simp
    ring
  · intro t z u v eq
    rw [saddle_eq,saddle_eq] at eq
    exact ⟨by simpa only [coordinate_u] using congrArg (uCoord f O) eq,
      by simpa only [coordinate_v] using congrArg (vCoord f O) eq⟩

theorem recover (g : Data a b O f s d r) (p : r ≠ 0) (h : a.score X = b.score X) :
    (saddle f O (rate s d) r).point (uCoord f O X) (vCoord f O X) = X := by
  have v := (g.equation _).mp h
  have e : -rate s d/r*uCoord f O X*vCoord f O X = wCoord f O X := by
    field_simp
    linarith
  rw [saddle_eq,e,read]

end
end Voronoi.Bisectors
