import Voronoi.LocalBits.Two

/-!
# Adding a binary choice to a local test
-/

namespace Voronoi.LocalBits

open Finset Exponent Exponent.Count StarTriples Compression Towers LocalKeys
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {r : Finset α → γ}

variable [MetricSpace Y]

theorem widen (v : Realizes M r Y h L n J K) (l : K ≤ G) :
    Realizes M r Y h L n J G := by
  obtain ⟨p,u,z⟩ := v
  exact ⟨p,u.gap l,z⟩

/-- Two extra rows allow an arbitrary dichotomy inside a fiber.
The same inner position type can be used on both pieces. -/
theorem partition [Finite α] [Nonempty Y] (a : Finset α → Prop) (k₀ : 1 < K) (n₀ : 0 < n)
    (v : ∀ F ⊆ M, F.Nonempty → ((∀ i ∈ F, a i) ∨ ∀ i ∈ F, ¬ a i) →
      Realizes F r Y h L n J K) :
    Realizes M r (ℝ × Y) h L (n+2) J K := by
  refine Test.refine (test a k₀) k₀.le n₀ ?_
  intro i m
  have t {j} (l : j ∈ Overlay.fiber M (key a) i) : a j ↔ a i :=
    same (mem_filter.mp l).2
  refine v _ (filter_subset _ _) ⟨i,mem_filter.mpr ⟨m,rfl⟩⟩ ?_
  by_cases d : a i
  · exact .inl (fun _ l => (t l).mpr d)
  exact .inr (fun _ l => mt (t l).mp d)

end
end Voronoi.LocalBits
