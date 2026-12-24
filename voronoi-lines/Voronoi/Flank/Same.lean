import Voronoi.Flank.Chord

/-!
# A length bound on one of two neighboring steps of a repeated pair
-/

namespace Voronoi.Flank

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
open Pitch

theorem same (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (z : Stations.Caps S b) (w : f.R.short i = f.R.short j) (l : Chosen f false c i j)
    (a : f.len i ≤ 16*R) (s : dist (f.pos i) (f.pos j) ≤ 10^55*(R+f.len j)) :
    f.len j ≤ 10^108*R := by
  by_cases h : f.len j ≤ R
  · linarith only [h,f.pl y.mem]
  have t := chord x y z (Dial.common w false) l (compared x y w false)
    (by change dist (f.pos i) (f.pos j) ≤ _; linarith only [not_le.mp h,s,f.pl y.mem])
  linarith only [t,a,f.pl x.mem]

theorem either (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (u : Good f k (ang f c k) J) (z : Stations.Caps S b)
    (w : f.R.short i = f.R.short j) (v : f.R.short i = f.R.short k)
    (l : 10^9*ang f c j ≤ ang f c i) (r : 10^9*ang f c i ≤ ang f c k)
    (a : f.len i ≤ 16*R) (s : dist (f.pos i) (f.pos j) ≤ 10^55*(R+f.len j))
    (t : dist (f.pos i) (f.pos k) ≤ 10^55*(R+f.len k)) :
    f.len j ≤ 10^108*R ∨ f.len k ≤ 10^108*R := by
  by_cases h : Left f false c i
  · exact .inl (same x y z w ⟨fun _ => l,fun g => (g h).elim⟩ a s)
  exact .inr (same x u z v ⟨fun g => (h g).elim,fun _ => r⟩ a t)

end
end Voronoi.Flank
