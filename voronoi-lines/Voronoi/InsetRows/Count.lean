import Voronoi.InsetRows.Test

/-!
# A single exponential pays for all marked names in one color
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

theorem count (a : Names s I key) (z : Paid p h m) (t : levels S.n = h)
    (o : Branches.Traversal w) (r : Needle.Prices S f.t f.R m)
    (y : RunsOf I (w ∘ s.fine) f.R.short key)
    (v : units I f.R.short key ≤ K₀) (c : ∀ e, units I (f.R.long e) s.coarse ≤ K₀) :
    I.card ≤ K₀ * Fine.shortCost m := by
  subst h
  obtain ⟨_,_,g,u,q⟩ := z
  exact FineLists.short (f.roles.valid.sub a.mem) ((card_le_card a.mem).trans (Needle.size S))
    u v (fun e => (Fine.map_record ..).trans (c e))
    ((a.between o).unique (y.unique g)) (q o a) (fun _ _ _ _ _ eq => eq)
    (Fine.transform ((s.localTravel r).1.sub a.mem) o)

end
end Voronoi.InsetRows
