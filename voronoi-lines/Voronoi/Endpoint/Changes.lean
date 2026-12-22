import Voronoi.Endpoint.Sizes

/-!
# All relevant changes occur at a listed level
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Grid

variable [Fintype α] [Fintype ι] (g : Grid p) (P : α → Finset ι)
variable {U V Z : Finset (Tag α ι)} {v : Tag α ι}

theorem change_level (h : g.bin P x (t-1) i ≠ g.bin P x t i) : t ∈ g.levels := by
  obtain ⟨j,a,b⟩ := Set.not_subset.mp (show ¬ (↑(g.bin P x t i) : Set ι) ⊆
      ↑(g.bin P x (t-1) i) from fun s =>
    h (Subset.antisymm (g.grow_bin P x i (Nat.sub_le ..)) s))
  obtain ⟨m,e⟩ := (g.member P).mp a
  have n : ¬g.meet x j i ≤ t-1 := fun q => b ((g.member P).mpr ⟨m,g.le.mp q⟩)
  have := g.le.mpr e
  have r : g.meet x j i = t := by omega
  exact r ▸ g.meet_mem _ _ _

omit [Fintype α] [Fintype ι] in
theorem change_exists {β : Type} (f : ℕ → β) (h : s ≤ t) (u : f s ≠ f t) :
    ∃ r, s < r ∧ r ≤ t ∧ f (r-1) ≠ f r := by
  induction t,h using Nat.le_induction with
  | base => exact (u rfl).elim
  | succ t h ih =>
    by_cases q : f t = f (t+1)
    · obtain ⟨r,l,p,e⟩ := ih (fun b => u (b.trans q))
      exact ⟨r,l,by omega,e⟩
    · exact ⟨t+1,by omega,le_rfl,by simpa using q⟩

end Grid

end
end Voronoi.Endpoint
