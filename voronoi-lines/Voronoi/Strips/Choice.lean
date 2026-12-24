import Voronoi.Strips.Peaks

/-!
# Choosing a whole group across a gap in radii
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

/-- Each inspected column stays close to a fixed point at its own scale. -/
theorem choice [Nonempty γ] (ord : Branches.Traversal w) (o : Ordered w a)
    (h : 1 ≤ H) (k : 1 ≤ K) (pack : Packing (E × ℝ) (H*K+2) D)
    {keep : γ → Prop} (locality : ∀ i v, keep v → dist (a i v).center O ≤ H*(a i v).radius)
    (many : 4*D < T.card)
    (far : ∀ i ∈ T, ∃ u, t ≤ (a i u).height) :
    ∃ i ∈ T, ∀ v, keep v → K*f.scale t ≤ (a i v).radius := by
  by_contra! e
  apply many.not_ge
  apply crossing (O:=O) ord o h k pack _ far
  intro i m
  obtain ⟨v,u,l⟩ := e i m
  exact ⟨v,locality i v u,l.le⟩

theorem first (ord : Branches.Traversal w) (o : Ordered w a)
    (h : 1 ≤ H) (k : 1 ≤ K) (pack : Packing (E × ℝ) (H*K+2) D)
    {v : γ} (locality : ∀ i, dist (a i v).center O ≤ H*(a i v).radius)
    (many : 4*D < T.card)
    (bound : ∀ i ∈ T, ∀ u, (a i u).radius ≤ f.scale t) :
    ∃ i, ∃ P : Node f, P.radius ≤ f.scale t ∧ ∀ u, P < a i u := by
  letI : Nonempty γ := ⟨v⟩
  have x : f.scale t ≤ K*f.scale t := le_mul_of_one_le_left (f.pos _).le k
  obtain ⟨i,_,P,p,c⟩ := inside (O:=O) (t:=t) ord o h k pack
    (fun j m => ⟨v,locality j,(bound j m v).trans x⟩) many
  exact ⟨i,P,f.strict.monotone p,c⟩

end
end Voronoi.Strips
