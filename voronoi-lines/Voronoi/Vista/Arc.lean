import Voronoi.Vista.Cost

/-!
# An origin for both outside edges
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

def Clean (b : Frame R3) (a₁ a₂ : Fin n → ℝ)
    (L : ι → S.label) (c d : ι × ι) :=
  ∀ i, Rim.view b (a₁ i) (a₂ i) S (L c.1) (L c.2) ∧
    Rim.view b (a₁ i) (a₂ i) S (L c.1) (L d.2) ∧
    Rim.view b (a₁ i) (a₂ i) S (L c.2) (L d.2)

namespace Rows
variable (h : Rows s e b ε a₁ a₂ E L name M r d₀)
include h

theorem origin (z : 3 ≤ n) (y : Clean b a₁ a₂ L c g')
    (g : Advice S b a₁ a₂ (origins S) G)
    (w : Medians.Fork E L false (signed ε G) a l' c g') :
    ∃ u v : Fin n, ∃ O, Origin s (r v c) (r u g') (L c.1) (L c.2) O := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  let t : Fin n := ⟨2,by omega⟩
  have iv : u < v := Nat.zero_lt_one
  have it : v < t := by exact Nat.lt_succ_self 1
  obtain ⟨p,q,m⟩ := y v
  have cd : c.1 = g'.1 := w.cd
  refine ⟨u,v,?_⟩
  exact Rim.choose g ⟨iv,it⟩ (h.at_left w.d cd u) (h.entry v c w.c)
    (h.at_left w.d cd t) (h.cell u t w.d) (h.entry v g' w.d).axis p q m
    (w.cd_le v) (h.close v u c w.c g' w.d cd) (h.shift u v t iv it c w.c g' w.d cd)

end Rows

end
end Voronoi.Vista
