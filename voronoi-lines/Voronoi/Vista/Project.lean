import Voronoi.Vista.Neighbors

/-!
# Excluding the ordered path on every regular sublist
-/

namespace Voronoi.Vista

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z w : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T W K R ρ κ η J : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Watch Arena Departure
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {b : Frame R3} {G : Fin n → S.label → ℝ} {a₁ a₂ : Fin n → ℝ}
variable {u v t₀ : Fin n}
open Rim Endpoint Timeline
variable {ι μ : Type} {E V : Finset (ι × ι)} {L : ι → S.label} {name : ι × ι → μ}
variable {r : Fin n → ι × ι → Finset S.label} {d₀ : Fin n → ι × ι → ℝ}
variable {M : ℕ} {a c l' g' : ι × ι}

namespace Rows
variable (h : Rows s e b ε a₁ a₂ E L name M r d₀)
include h

theorem exclude (z : 3 ≤ n) (t : Arena.count χ ≤ n) (y : Clean b a₁ a₂ L c g')
    (g : Advice S b a₁ a₂ (origins S) G)
    (w : Medians.Fork E L false (signed ε G) a l' c g') : False := by
  obtain ⟨u,v,O,o⟩ := h.origin z y g w
  obtain ⟨ac,bd,cb⟩ := h.colors w v
  apply Arena.test g h.sign t o.mem (a:=L a.1) (b:=L c.2) (c:=L c.1) (d:=L g'.2)
    w.left w.diff ac bd cb (h.cap w)
  · intro j
    exact ⟨w.ac_le j,(Rim.before g (h.entry j c w.c) (y j).1).le,w.cd_le j⟩
  · exact fun i => (h.neighbors w o i).1
  · exact fun i => (h.neighbors w o i).2

end Rows

end
end Voronoi.Vista
