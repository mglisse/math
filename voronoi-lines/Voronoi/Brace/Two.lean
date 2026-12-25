import Voronoi.Brace.Strong

/-!
# When both turns are small the earlier radius is larger
-/

namespace Voronoi.Brace

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}

structure Draw (s : Scene f) (rep : Finset S.label → Finset S.label)
    (c : Frame R3) (i j k : Finset S.label) : Prop where
  choice : k = i ∨ k = j
  low : theta f j ≤ 10^21*ang f c k
  valid : Valid s rep c k

theorem two (h : Batch.Data f I .stable n) (w : Pupil.Chosen f I)
    (mi : i ∈ I) (mj : j ∈ I) (p : f.R.short i = f.R.short j)
    (v : time I f i < time I f j) (q : theta f j ≤ theta f i)
    (x : 10^21*ang f c i ≤ theta f i) (y : 2*10^19*ang f c j ≤ theta f j) :
    theta f j ≤ 10^21*ang f c i ∧ S.r j ≤ S.r i := by
  have b : i ≠ j := fun z => v.ne (congrArg (time I f) z)
  have m : delta f false i j ≤ ang f c i + ang f c j := Tripod.triangle ..
  have r := tp f (h.mem mj)
  have l := w.decrease h mi mj p b (by linarith only [x,y,m,q,r])
  have t := w.separation h mi mj p b
  refine ⟨?_,by linarith only [Dial.band f (h.mem mj) (h.mem mi) l,S.positive_r _ (h.mem mj)]⟩
  rcases t with t|t <;> linarith only [x,y,t,m,q,r]

end
end Voronoi.Brace
