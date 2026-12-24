import Voronoi.Vista.Restrict

/-!
# Two incidences with the same physical neighbor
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

theorem ordered (p : a ∈ E) (q : c ∈ E) (t : a.1 = c.1) (w : L a.2 = L c.2)
    (l : u < v) (k : v < t₀) (m : Rim.view b (a₁ v) (a₂ v) S (L a.1) (L a.2)) :
    Rim.size s (r v a) ≤ Rim.size s (r u c) := by
  by_contra! r'
  have j := h.at_left q t u
  have g := h.at_left q t t₀
  rw [← w] at j g
  have y := h.close v u _ p _ q t
  rw [max_eq_left r'.le] at y
  exact Rim.unique ⟨⟨l,k⟩,j,h.entry v a p,g,h.cell u t₀ q,r',y,h.shift u v t₀ l k _ p _ q t r'⟩
    h.windows m

theorem le (p : a ∈ E) (q : c ∈ E) (t : a.1 = c.1) (w : L a.2 = L c.2)
    (z : 6 ≤ n) (u v : Fin n) : Rim.size s (r u a) ≤ Rim.size s (r v c) := by
  obtain ⟨j,l⟩ := h.views (L a.1) (L a.2) (L c.2) (m:=3) z
  have y := h.ordered p q t w (j.strictMono (show (0:Fin 3) < 1 by decide))
    (j.strictMono (show (1:Fin 3) < 2 by decide)) (l 1).1
  unfold Rim.size at y ⊢
  rwa [h.cell (j 1) u p,h.cell (j 0) v q] at y

theorem equal (p : a ∈ E) (q : c ∈ E) (t : a.1 = c.1) (w : L a.2 = L c.2)
    (z : 6 ≤ n) (u : Fin n) : s.coarse (r u a) = s.coarse (r u c) := by
  have g := h.le q p t.symm w.symm z u u
  have y := h.close u u _ p _ q t
  rw [max_eq_left g] at y
  have i := h.entry u a p
  have j := h.at_left q t u
  have b : f.R.long e (r u a) = f.R.long e (r u c) := by rw [i.pair,j.pair,w]
  exact Rim.scale i.mem j.mem b g (Rim.near i.mem j.mem i.hit.left j.hit.left g y)
    (i.span.trans ((h.le p q t w z u u).trans
      (le_mul_of_one_le_left (Rim.positive s _).le (by norm_num))))

end Rows

end
end Voronoi.Vista
