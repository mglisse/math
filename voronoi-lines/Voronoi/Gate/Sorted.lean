import Voronoi.Gate.Bundle

/-!
# The small case retains the band but can forget the ancestor
-/

namespace Voronoi.Gate

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

abbrev Records (s : Scene f) (I : Finset (Finset S.label))
    (q : Finset S.label → s.Cell) (h K₀ n : ℕ) :=
  Fine.Ready I f.R s.coarse s.fine s.bottom q (Sentry.Seen s) (Guard.band S) h K₀ n

theorem sorted (z : Task p h n m) (c : Gain.Paid p h n) (eq : levels S.n = h)
    (o : Branches.Traversal w) (a : Needle.Prices S f.t f.R n)
    (u : Shelter.Clean f) (l : 1 ≤ n) (v : Mast.Sorted f I name)
    (d : units I f.R.short name ≤ K₀) (r : Records s I r₁' h K₀ n) :
    I.card ≤ K₀*Revisits.smaller n m := by
  obtain ⟨b,t⟩ := Peak.maxima f I
  obtain ⟨J,j,y,g,long,x,x',_,short⟩ := Revisits.close r
    (Peak.closed c eq o a u v d l t)
  have pay : J.card ≤ K₀*(Revisits.closeCount n+1)*m := by
    refine z s eq u J _ ⟨j.trans v.sub,r.single.sub j,long,.inl ⟨?_,?_⟩⟩
    · exact fun _ h => Peak.final v.toNames u t (j h) (g _ h).1 (g _ h).2
    refine (show units J f.R.short (Guard.band S) ≤ units J f.R.short
      (fun i => (x i,x' i,Guard.band S i)) from ?_).trans short
    apply Lanes.reduce
    intro i _ k _ _ e
    exact congrArg (fun z => z.2.2) e
  exact (y.trans (Nat.add_le_add_left pay _)).trans_eq (by unfold Revisits.smaller; ring)

end
end Voronoi.Gate
