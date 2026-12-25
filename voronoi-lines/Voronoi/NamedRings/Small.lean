import Voronoi.NamedRings.Full

/-!
# At most four names are used at any one time
-/

namespace Voronoi.NamedRings

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder Compression Mount LocalKeys LocalMount
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}
variable {κ : Type} {π₀ : κ → S.label} {name : S.label → S.label → κ}
variable {f : Finset S.label → Finset κ}
variable [LinearOrder κ] [Fintype κ]

theorem small (p : Copies.Names S.M π₀ name f) : Rounding.Small (events S π₀ f) := by
  intro x i
  by_cases a : mark S i ∈ S.M
  · have c := (p.size _ a).le.trans (S.cap _ a)
    refine (card_le_card ?_).trans c
    intro y l
    rcases (mem_filter.mp l).2 with r|r
    · exact (mem_two.mp (mem_filter.mp r).2).2.1
    exact (mem_two.mp (mem_filter.mp r).2).1
  have z : ∀ e : κ × κ, i ∉ events S π₀ f e :=
    fun _ m => a (real_pair (mem_filter.mp m).1)
  simp [Rounding.crowd,z]

end
end Voronoi.NamedRings
