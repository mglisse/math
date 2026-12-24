import Voronoi.Strips.Middle

/-!
# A bound on rows that meet opposite sides of a fixed scale
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

variable [Nonempty γ]

theorem inside (ord : Branches.Traversal w) (o : Ordered w a)
    (h : 1 ≤ H) (k : 1 ≤ K) (pack : Packing (E × ℝ) (H*K+2) D)
    (near : ∀ i ∈ T, ∃ u, dist (a i u).center O ≤ H*(a i u).radius ∧
      (a i u).radius ≤ K * f.scale t) (many : 4*D < T.card) :
    ∃ j ∈ T, ∃ P : Node f, P.height ≤ t ∧ ∀ z, P < a j z := by
  choose! u l r using near
  have b := packed (y:=fun i => a i (u i)) h k pack l r
  obtain ⟨i,_,j,m,k,_,x,y,s⟩ := three _ b many
  exact ⟨j,m,middle ord o x y s⟩

theorem crossing (ord : Branches.Traversal w) (o : Ordered w a)
    (h : 1 ≤ H) (k : 1 ≤ K) (pack : Packing (E × ℝ) (H*K+2) D)
    (near : ∀ i ∈ T, ∃ u, dist (a i u).center O ≤ H*(a i u).radius ∧
      (a i u).radius ≤ K * f.scale t)
    (far : ∀ i ∈ T, ∃ u, t ≤ (a i u).height) :
    T.card ≤ 4*D := by
  by_contra! e
  obtain ⟨j,l,P,p,c⟩ := inside ord o h k pack near e
  obtain ⟨u,v⟩ := far j l
  exact ((Node.ht (c u)).trans_le p).not_ge v

end
end Voronoi.Strips
