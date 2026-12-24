import Voronoi.Reeds.Bound

/-!
# The two extreme steps cannot both be long
-/

namespace Voronoi.Reeds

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
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {names : ι × ι → Tape.Row s ℕ Unit}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {v₁ v₂ v₃ : Fin h}

namespace View
variable (t : View s I b ε K₀ n m q₂ S₀ E₀ L₁ r₀ M c)
include t

theorem unique (l : u < v₁) (o : v₁ < v₂) (r : v₂ < v₃)
    (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (z : Tines.labels L₁ a₀ = Tines.labels L₁ c₀)
    (y : q₂ (r₀ u a₀).val < q₂ (r₀ u c₀).val) : False := by
  obtain ⟨d,a⟩ := t.larger p q v₂ l z y
  obtain ⟨e,b⟩ := t.larger p q v₂ ((l.trans o).trans r) z y
  have x := t.good o p
  have k := Flank.either x (t.good l q) (t.good r q) t.data.aim.caps
    (t.rows.common p q z v₂ v₁) (t.rows.common p q z v₂ v₃)
    (t.gap o q p) (t.gap r p q) (R:=basic f (r₀ v₂ a₀).val)
    (by linarith only [Pointer.room f x.mem,f.pl x.mem]) a b
  exact k.elim d.not_ge e.not_ge

end View

end
end Voronoi.Reeds
