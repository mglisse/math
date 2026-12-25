import Voronoi.NamedRings.Small

/-!
# Using the ordinary ordered sheet after projection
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

theorem geometric (k : 1 ≤ K) (z : Copies.Names S.M π₀ name f)
    (test : ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {A : Sheet S Z n},
      Fintype.card Z ≤ LocalRings.slots κ (Time S) → StarSelect.Synced name V univ A.l →
      Ordered p A V univ L K → ThinAt V univ J) :
    LocalRings.Geometric (p.place ∘ π₀) (events S π₀ f) L n J (16*K) := by
  intro Z β _ e V R n c a h
  have v := domain z
  have u := fun i => v.valid (h i)
  have f₀ := NamedGrid.projected c u
  have s := NamedGrid.synced c u
  obtain ⟨C,X,w⟩ := LocalMount.choices (p:=p) (f:=NamedGrid.down π₀ ∘ e)
    (fun i => v.project (h i))
  have r := test n s (w.ordered k f₀ a)
  rwa [ThinAt,Log.Cut.Overlap.Thin,Log.Cut.Overlap.mass,card_univ] at r

end
end Voronoi.NamedRings
