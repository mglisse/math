import Voronoi.Vista.Repeat

/-!
# From a physical neighbor to a single row name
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

theorem unique (p : a ∈ E) (q : c ∈ E) (z : 6 ≤ n) (k : Bool)
    (t : Endpoint.side k a = Endpoint.side k c)
    (w : L (Endpoint.side (!k) a) = L (Endpoint.side (!k) c)) : name a = name c := by
  let u : Fin n := ⟨0,by omega⟩
  cases k
  · exact h.label u u a p c q (congrArg L t) w (h.equal p q t w z u)
  exact h.label u u a p c q w (congrArg L t) (h.copy u u a p c q t)

theorem multiplicity (z : 6 ≤ n) : Medians.Multiplicity E L M := by
  intro k x y
  let U := E.filter fun a => Endpoint.side k a = x ∧ L (Endpoint.side (!k) a) = y
  suffices U.card ≤ M by convert this using 4
  rcases U.eq_empty_or_nonempty with l|⟨a,r⟩
  · simp [l]
  obtain ⟨p,t,w⟩ := mem_filter.mp r
  apply le_trans _ (h.price k x (name a))
  refine card_le_card (fun c q => ?_)
  obtain ⟨g,i,j⟩ := mem_filter.mp q
  exact mem_filter.mpr ⟨g,i,h.unique g p z k (i.trans t.symm) (j.trans w.symm)⟩

end Rows

end
end Voronoi.Vista
