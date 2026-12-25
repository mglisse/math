import Voronoi.RowScales.Fit

/-!
# Bounding a row seen from its reference point
-/

namespace Voronoi.RowScales

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

def scale (x : γ → Node f) := f.scale (height x)

theorem pos (x : γ → Node f) : 0 < scale x := f.pos _

theorem radius (x : γ → Node f) (i : γ) : (x i).radius ≤ scale x := (fits x).1 i

def Close (x : γ → Node f) (p : E) :=
  ∃ i, dist p (x i).center ≤ 48*(x i).radius

theorem Close.row {x : γ → Node f} {p : E} (h : Close x p) (j : γ) :
    dist (x j).center p ≤ 112*scale x := by
  obtain ⟨i,u⟩ := h
  have v : dist (x j).center (x i).center ≤ 64*scale x := (fits x).2 _ _
  linarith only [v,u,radius x i,dist_triangle_right (x j).center p (x i).center,
    dist_comm (x i).center p,dist_comm (x j).center (x i).center]

theorem Close.cover {x : γ → Node f} {p p' : E} (h : Close x p)
    (g : Close x p') : dist p p' ≤ 160*scale x := by
  obtain ⟨i,u⟩ := h
  linarith only [dist_triangle p (x i).center p',g.row i,u,radius x i]

def size (O : E) (A : Node f) := max (dist A.center O) A.radius

theorem size_pos (O : E) (A : Node f) : 0 < size O A := lt_of_lt_of_le A.pos (le_max_right ..)

def Around (O : E) (x : γ → Node f) := ∀ j, size O (x j) ≤ 1024*scale x

theorem Close.around {x : γ → Node f} {p : E} (h : Close x p)
    (l : dist p O ≤ 512*scale x) : Around O x := by
  intro j
  refine max_le ?_ ?_
  · linarith only [h.row j,l,dist_triangle (x j).center p O,pos x]
  linarith only [radius x j,pos x]

end
end Voronoi.RowScales
