import Voronoi.PairLists.Node

/-!
# Separating the top and bottom cells of two successive requests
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

def Along (p q r : ι → γ) (w : γ → τ) (i j : ι) :=
  q i ≤ r j ∧ (w (q i) < w (q j) → q i < p j)

def Route (I : Finset ι) (p q r : ι → γ) (e : ι → α × α) (w : γ → τ) (h b D : ℕ) :=
  RunLists.Test I (w ∘ q) e (Along p q r w) h b D

theorem Route.sub (a : Route I p q r e w h b D) (s : J ⊆ I) :
    Route J p q r e w h b D :=
  RunLists.Test.sub a s

theorem Route.lower (a : Route I p q r e w h b D) (g : ∀ i ∈ I, t₀ i ≤ r i) :
    Route I p q t₀ e w h b D :=
  fun sz t => a sz (t.weak (Subset.refl I)
    (fun _ _ _ mj _ l => ⟨l.1.trans (g _ mj),l.2⟩))

theorem Route.ready [Fintype γ] [Fintype α] (a : Route I p q r e w h b D)
    (tree : Tree γ F) (ord : Traversal w) (sz : I.card ≤ 2^h) (big : 2 ≤ b)
    (low : ∀ i ∈ I, p i ≤ q i) (sub : ∀ i ∈ I, q i ≤ r i) :
    CellLists.Ready I (w ∘ p) (w ∘ q) e (Lanes.key I e r q)
      (LocalGrid.price b h) (LocalGrid.price b h * D) := by
  apply RunLists.Test.ready a sz big (Lanes.runs tree ord sub e)
  intro i _ j m _ eq apart
  have t := (low _ m).trans (sub _ m)
  have g : q i ≤ r j := Lanes.shared sub m eq.symm
  refine ⟨g,fun lt => ?_⟩
  have no : ¬ p j ≤ q i := fun h => (apart lt).not_ge (ord.mono h)
  exact lt_of_le_not_ge ((tree.chain g t).resolve_right no) no

end
end Voronoi.PairLists
