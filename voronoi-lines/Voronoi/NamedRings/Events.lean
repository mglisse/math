import Voronoi.NamedGrid.Distance
import Voronoi.NamedKeys.Pieces
import Voronoi.LocalMount.Fees

/-!
# Restricting to events witnessed by a pair of names
-/

namespace Voronoi.NamedRings

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys LocalMount
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}
variable {κ : Type} {π₀ : κ → S.label} {name : S.label → S.label → κ}
variable {f : Finset S.label → Finset κ}

variable [LinearOrder κ]

def events (S : Sample R3 (some d)) (π₀ : κ → S.label) (f : Finset S.label → Finset κ)
    (e : κ × κ) :=
  (pairs S (Prod.map π₀ π₀ e)).filter fun i => e ∈ two (f (mark S i))

theorem domain (p : Copies.Names S.M π₀ name f) :
    NamedGrid.Domain π₀ name (events S π₀ f) (pairs S) := by
  refine ⟨fun _ => filter_subset _ _,?_⟩
  rintro e ⟨i,m⟩
  obtain ⟨l,r⟩ := mem_filter.mp m
  exact (p.pair _ (real_pair l) e r).2

theorem used (S : Sample R3 (some d)) (π₀ : κ → S.label) (f : Finset S.label → Finset κ)
    (e : κ × κ) (u : (events S π₀ f e).Nonempty) : e ∈ support (S.M.image f) := by
  obtain ⟨i,m⟩ := u
  obtain ⟨l,r⟩ := mem_filter.mp m
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (real_pair l),r⟩

end
end Voronoi.NamedRings
