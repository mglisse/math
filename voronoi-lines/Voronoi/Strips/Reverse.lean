import Voronoi.Strips.Horizon

/-!
# Reversing the selected rows on each individual branch
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

variable {cell : ι → Node f} {X : ι → Bool → E}
variable {g : Fin m → γ → ι} {s : ℝ} {i j : Fin n}

theorem reverse {b : Fin n → γ → Fin m}
    (x : Horizon.Ranges cell X (fun t v => g (b t v) v) O s R)
    (h : 1 < R) (ord : Branches.Traversal w) (sorted : Horizon.Ordered w cell g)
    {r : ι → Node f} (branch : ∀ i j u, cell (g i u) ≤ r (g j u)) (a : γ)
    (e : i < j) : b j a < b i a := by
  let G (t : Fin m) (_ : Unit) := g t a
  have y : Horizon.Ranges cell X (fun t => G (b t a)) O s R :=
    ⟨x.pos,fun t _ => x.near t a,fun t _ => x.low t a,
      fun t u p _ _ => x.grow t u p a a⟩
  exact Horizon.Ranges.reverse (a₀:=G) (b':=fun t => b t a) y h ord
    (fun t u p _ _ => sorted t u p a a) (r:=r) (fun t u _ => branch t u a) () e

end
end Voronoi.Strips
