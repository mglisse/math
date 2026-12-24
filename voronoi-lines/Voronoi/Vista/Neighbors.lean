import Voronoi.Vista.Arc

/-!
# The two tests at the path endpoints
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

theorem neighbors (w : Medians.Fork E L false (signed ε G) a l' c g')
    (o : Origin s (r v c) (r u g') (L c.1) (L c.2) O) (i : Fin n) :
    Seen S b (a₁ i) (a₂ i) O (L a.1) (L c.2) (L c.1) ∧
    Seen S b (a₁ i) (a₂ i) O (L c.1) (L g'.2) (L c.2) := by
  have cd : c.1 = g'.1 := w.cd
  have ac : a.2 = c.2 := w.ac
  have t := h.entry v c w.c
  have j := h.at_left w.d cd u
  exact o.seen t.mem j.mem t.hit.left j.hit.left
    (h.at_right w.a ac.symm i) (h.at_left w.d cd i)
    (h.copy i v _ w.a _ w.c ac) (h.cell i u w.d)

theorem colors (w : Medians.Fork E L false (signed ε G) a l' c g') (i : Fin n) :
    S.color (L a.1) = S.color (L c.1) ∧ S.color (L c.2) = S.color (L g'.2) ∧
      S.color (L c.1) ≠ S.color (L c.2) :=
  ⟨((h.entry i _ w.a).color (h.entry i _ w.c)).1,
    ((h.entry i _ w.c).color (h.entry i _ w.d)).2,(h.entry i _ w.c).hit.ne_color⟩

theorem cap (w : Medians.Fork E L false (signed ε G) a l' c g') (i : Fin n)
    (x : S.label) (v : x ∈ ({L a.1,L c.2,L c.1,L g'.2} : Finset S.label)) :
    Framed b (a₁ i) (S.L x) := by
  simp only [mem_insert,mem_singleton] at v
  rcases v with rfl|rfl|rfl|rfl
  · exact (h.entry i _ w.a).cap
  · exact (h.entry i _ w.c).axis
  · exact (h.entry i _ w.c).cap
  · exact (h.entry i _ w.d).axis

end Rows

end
end Voronoi.Vista
