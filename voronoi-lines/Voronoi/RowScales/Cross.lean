import Voronoi.RowScales.Packing

/-!
# A row with all its cells outside a prescribed scale
-/

namespace Voronoi.RowScales

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

variable [Nonempty γ]

theorem crossing (ord : Branches.Traversal w) (o : Strips.Ordered w a)
    (pack : Packing (E × ℝ) (64*K+2) D)
    (near : ∀ i ∈ T, ∃ u, size O (a i u) ≤ 64*K*f.scale t)
    (far : ∀ i ∈ T, t ≤ height (a i)) : T.card ≤ 4*D := by
  by_contra! e
  choose! u small using near
  obtain ⟨i,_,j,m,k,_,x,y,s⟩ :=
    Strips.three _ (packed (y:=fun i => a i (u i)) pack small) e
  obtain ⟨P,p,c⟩ := Strips.middle ord o x y s
  exact ((contained c).trans_le p).not_ge (far j m)

theorem outside (ord : Branches.Traversal w) (o : Strips.Ordered w a)
    (pack : Packing (E × ℝ) (64*K+2) D) (many : 4*D < T.card)
    (far : ∀ i ∈ T, t ≤ height (a i)) (O : E) :
    ∃ i ∈ T, ∀ u, 64*K*f.scale t < size O (a i u) := by
  by_contra! h
  exact many.not_ge (crossing ord o pack h far)

end
end Voronoi.RowScales
