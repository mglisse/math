import Voronoi.ChangingRanks.Longer

/-!
# Allowing the fixed tie rule in the comparison words
-/

namespace Voronoi.ChangingRanks

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts
open scoped Classical
noncomputable section

variable {α β γ δ ι : Type} {h m k r b : ℕ} {a : Bool}
variable {X : ι → Measure β h} {B : Measure β h} {D : Data α ι h}
variable {v w : α → β} {H : ι → ℝ} {e f : α} {i : ι} {S T E : Finset α}
variable {W U : Finset ι} {p : ι → δ → ℝ}

open Alternation (roles tint tip Drawn)

theorem first {c : α → ℕ} (p : WellOrderingRel e f) :
    earlier c e f ↔ c e ≤ c f :=
  ⟨fun q => q.elim (fun l => l.le) (fun u => u.1.le),fun q =>
    q.lt_or_eq.elim Or.inl (fun u => .inr ⟨u,p⟩)⟩

theorem second {c : α → ℕ} (p : ¬WellOrderingRel e f) :
    earlier c e f ↔ ¬c f ≤ c e := by simp [earlier,p]

theorem ordered (z : Ends X H γ m) (j : Bool → γ)
    (u : ∀ e ∈ E, ∀ i ∈ W, z.id v w e i = j)
    (p : ∀ e ∈ E, ∀ i ∈ W, Cross (X i) (v e) (w e)) :
    SignWords.Ordered (roles v w) E W (fun i => tint (X i) v w) H m := by
  intro a e l f r _ d
  let c := z.view v w (!a)
  let t (e : α) := c.entry e (j (!a))
  have b (x) (y) (eq : roles v w a x = roles v w a y) (s : x ∈ E) (w' : y ∈ E)
      (i) (v' : i ∈ W) :
      tint (X i) v w x ≤ tint (X i) v w y ↔ t x (H i) ≤ t y (H i) := by
    rw [no_larger (p _ s _ v') (p _ w' _ v') eq,
      fixed z j u (!a) s v',fixed z j u (!a) w' v']
  by_cases g : WellOrderingRel e f
  · exact ⟨_,c.compare e f (j (!a)) (j (!a)),fun i h => (first g).trans (b e f d l r i h)⟩
  exact ⟨_,(c.compare f e (j (!a)) (j (!a))).not,
    fun i h => (second g).trans (b f e d.symm r l i h).not⟩

end
end Voronoi.ChangingRanks
