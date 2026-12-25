import Voronoi.PairLists.Paths

/-!
# Records at the two long pairs and their local tests
-/

namespace Voronoi.PairLists

open Finset Timeline Tickets Branches CellLists Compression StarTriples Endpoint RunLists
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν Z : Type}
variable {I J : Finset ι} {i j : ι} {E W : Finset Z} {z u v : Z}
variable {p q r : ι → γ} {e : ι → α × α} {k : ι → κ} {R R' : ι → ι → Prop}
variable {x y : ι → τ} {w w' : γ → τ} {t : ι → ν}
variable {b n C D K L h m N F : ℕ}
variable {V : Bool → Z → β} {l : Z → α × α} {X : Fin b → Z → ι} {a : Bool}
variable {A : α × α → Finset ν} {P : α → Finset ν}
variable {c₀ : Trio ι α} {A₀ : Bool → ι → γ} {t₀ d₀ : ι → γ}
variable [PartialOrder γ] [LinearOrder τ]

structure Stock (I : Finset ι) (c₀ : Trio ι α) (w : γ → τ) (p r : ι → γ)
    (s : Bool → ι → γ) (h K N : ℕ) : Prop where
  size : I.card ≤ 2^h
  actual : ∀ c, units I (c₀.long c) (s c) ≤ K
  listed : ∀ c, ∀ i ∈ I, p i ≤ s c i
  below : ∀ c, ∀ i ∈ I, s c i ≤ r i
  tests : ∃ b D L, RunLists.Cost L h b D N ∧ ∀ c, Repeated I p r (c₀.long c) w h b D

theorem Stock.sub (u : Stock I c₀ w p r A₀ h K N) (s : J ⊆ I) :
    Stock J c₀ w p r A₀ h K N := by
  obtain ⟨b,D,L,y,t⟩ := u.tests
  exact ⟨(card_le_card s).trans u.size,fun c => (units_sub s _ _).trans (u.actual c),
    fun c _ m => u.listed c _ (s m),fun c _ m => u.below c _ (s m),
    b,D,L,y,fun c => Repeated.sub (t c) s⟩

theorem Stock.tables [Fintype α] [Fintype γ] (u : Stock I c₀ w p r A₀ h K N)
    (tree : Tree γ F) (ord : Traversal w) : Depot.Lists I c₀ w p A₀ (N*(2*K)) N := by
  obtain ⟨b,D,L,y,t⟩ := u.tests
  intro c
  exact Repeated.ends (Repeated.lower (t c) (u.below c)) tree ord u.size y
    (u.listed c) (u.actual c)

end
end Voronoi.PairLists
