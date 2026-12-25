import Voronoi.Strips.Series

/-!
# A single scale accounting for both radii and distances within a row
-/

namespace Voronoi.RowScales

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

def Fits (x : γ → Node f) (t : ℕ) :=
  (∀ i, (x i).radius ≤ f.scale t) ∧
  ∀ i j, dist (x i).center (x j).center ≤ 64*f.scale t

theorem top (x : γ → Node f) : Fits x f.top := by
  refine ⟨fun i => f.strict.monotone (x i).top,?_⟩
  intro i j
  obtain ⟨P,l,r⟩ := Node.joint (x i) (x j)
  linarith only [Node.close l,Node.close r,f.strict.monotone P.top,f.pos f.top,
    dist_triangle_left (x i).center (x j).center P.center,
    dist_comm (x i).center P.center,dist_comm (x j).center P.center]

def height (x : γ → Node f) := Nat.find (show ∃ t, Fits x t from ⟨_,top x⟩)

theorem fits (x : γ → Node f) : Fits x (height x) := Nat.find_spec _

theorem contained [Nonempty γ] {x : γ → Node f} (u : ∀ i, P < x i) :
    height x < P.height := by
  have pos := Node.ht (u (Classical.arbitrary γ))
  let t := P.height-1
  have e : f.scale P.height = 16*f.scale t := by
    simpa only [t,Nat.sub_add_cancel (show 1 ≤ P.height by omega)] using f.step t
  have fit : Fits x t := by
    refine ⟨fun i => f.strict.monotone (show (x i).height ≤ t by
      have := Node.ht (u i); unfold t; omega),?_⟩
    intro i j
    linarith only [Node.close (u i).le,Node.close (u j).le,e,
      dist_triangle_left (x i).center (x j).center P.center,
      dist_comm (x i).center P.center,dist_comm (x j).center P.center]
  have low : height x ≤ t := Nat.find_min' _ fit
  unfold t at low
  omega

end
end Voronoi.RowScales
