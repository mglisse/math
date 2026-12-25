import Voronoi.InsetRows.Count

/-!
# Preparing separated names for arbitrary colors
-/

namespace Voronoi.InsetRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Batch Inset
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I : Finset (Finset S.label)} {K₀ L₀ : ℕ} {zone : Batch.Zone}
variable {κ : Type} {key : Finset S.label → κ}

theorem price (y : Book s I key K₀) (c : Listed s I zone K₀ n)
    (z : Paid p h m) (t : levels S.n = h) (r : Needle.Available (χ:=some d) h m)
    (v : Condense.Spread f I (row f key)) : I.card ≤ K₀ * (8*Fine.shortCost m) := by
  obtain ⟨w,_,o⟩ := Node.walks s.net.f
  rw [show K₀*(8*Fine.shortCost m) = 4*((2*K₀)*Fine.shortCost m) by ring]
  apply Condense.four I (Glint.color s false)
  intro J j a
  have b := y.sub j
  have u : Names s J key := ⟨b.mem,b.share,fun _ mi _ mj => v (j mi) (j mj),a⟩
  apply count u z t o.left (r t f.roles f.measured) (b.runs _ o.left) b.cheap
  intro e
  exact ((c.sub j).long e).trans (by omega)

theorem prepared (y : Book s I key K₀) (c : Listed s I zone K₀ n)
    (z : Paid p h m) (t : levels S.n = h) (r : Needle.Available (χ:=some d) h m) :
    Condense.Prepared f I (row f key) (K₀ * (8*Fine.shortCost m)) := by
  obtain ⟨J,j,v,w⟩ := Condense.choose f c.mem (row f key)
  exact ⟨J,j,price (y.sub j) (c.sub j) z t r v,w⟩

end
end Voronoi.InsetRows
