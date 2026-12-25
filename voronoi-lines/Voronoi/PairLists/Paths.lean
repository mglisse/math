import Voronoi.PairLists.Route

/-!
# Files in both orders with shared records below each path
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

def PathTest (I : Finset ι) (p q r : ι → γ) (e : ι → α × α)
    (w w' : γ → τ) (h F N : ℕ) :=
  ∃ b D, RunLists.Cost F h b D N ∧ Route I p q r e w h b D ∧ Route I p q r e w' h b D

theorem PathTest.sub (u : PathTest I p q r e w w' h F N) (s : J ⊆ I) :
    PathTest J p q r e w w' h F N := by
  obtain ⟨b,D,a,x,y⟩ := u
  exact ⟨b,D,a,Route.sub x s,Route.sub y s⟩

theorem PathTest.lower (u : PathTest I p q r e w w' h F N) (l : ∀ i ∈ I, t₀ i ≤ r i) :
    PathTest I p q t₀ e w w' h F N := by
  obtain ⟨b,D,a,x,y⟩ := u
  exact ⟨b,D,a,Route.lower x l,Route.lower y l⟩

theorem PathTest.get [Fintype γ] [Nonempty γ] [Fintype α] (u : PathTest I p q r e w w' h F N)
    (tree : Tree γ F) (ord : Walks w w') (size : I.card ≤ 2^h)
    (lo : ∀ i ∈ I, p i ≤ q i) (hi : ∀ i ∈ I, q i ≤ r i) (price : units I e r ≤ K) :
    Nonempty (Lanes.File I p q e w w' (2*K*N) N) := by
  obtain ⟨b,D,a,x,y⟩ := u
  obtain ⟨z⟩ := CellLists.file tree ord lo ((Lanes.cheap tree hi e).trans (Nat.mul_le_mul_left 2 price))
    (Lanes.runs tree ord.left hi e) (Lanes.runs tree ord.right hi e)
    (Route.ready x tree ord.left size a.big lo hi) (Route.ready y tree ord.right size a.big lo hi)
  exact CellLists.larger z a.le

end
end Voronoi.PairLists
