import Voronoi.Farthest.Prefix

/-!
# A point on each line with no closer predecessor
-/

namespace Voronoi.Farthest

open Finset
open scoped Classical
noncomputable section

variable {α β E : Type} [PseudoMetricSpace E] {V U : Finset α} {x y z : α} {a b : ℝ}
variable {f : α → β} {Z : α → E} {r : α → ℕ} {m n : ℕ}

theorem initial (f : α → β) (Z : α → E) (V : Finset α) (h : n ≤ V.card) :
    ∃ U r, Prefix f Z V U r ∧ U.card = n := by
  induction n with
  | zero => exact ⟨∅,_,Prefix.empty f Z V,card_empty⟩
  | succ n ih =>
    obtain ⟨U,r,v,c⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨W,r',b,d⟩ := v.add (show U ⊂ V from
      ⟨v.sub,by intro eq; have e := card_le_card eq; omega⟩)
    exact ⟨W,r',b,d.trans (congrArg (· + 1) c)⟩

/-- One priority works at all scales. At distance at most a from x
there is a copy y of the same label. The closed ball of radius a at
y contains no earlier copy of this label. -/
theorem priority (V : Finset α) (f : α → β) (Z : α → E) :
    ∃ r, ∀ x ∈ V, ∀ a, 0 ≤ a → Private f Z V r x a := by
  obtain ⟨U,r,v,c⟩ := initial f Z V (le_refl _)
  obtain rfl := eq_of_subset_of_card_le v.sub c.ge
  exact ⟨r,fun x m a p => v.done a p (fun y h => ⟨y,h,rfl,(dist_self _).le.trans p⟩) x m⟩

end
end Voronoi.Farthest
