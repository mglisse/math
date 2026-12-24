import Voronoi.Strips.Series

/-!
# Joint selection when all columns stay close to one point
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

theorem common [Fintype γ] [Nonempty γ] (ord : Branches.Traversal w) (o : Ordered w a)
    (h : 1 ≤ H) (k : 1 ≤ K) (pack : Packing (E × ℝ) (H*K+2) D)
    (cap : steps D b ≤ m) (locality : ∀ i v, dist (a i v).center O ≤ H*(a i v).radius) :
    ∃ (d : Annuli b K) (r : Fin b → Fin m),
      ∀ j v, (a (r j) v).radius ∈ Set.Icc (d.lo j) (d.hi j) := by
  obtain ⟨d,_,_,_,_,r,c⟩ := series ord o h k pack cap (fun _ : Unit => O) (fun _ _ => True)
    (fun _ => ⟨Classical.arbitrary γ,trivial⟩) (fun i _ v _ => locality i v)
  exact ⟨d,fun j => r j (),fun j v => c j () v trivial⟩

end
end Voronoi.Strips
