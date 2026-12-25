import Voronoi.RunLists.Ends
import Voronoi.Double.Launch

/-!
# Repeated names on a common branch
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

def Below (q r : ι → γ) (i j : ι) := q i ≤ r j

def Repeated (I : Finset ι) (q r : ι → γ) (e : ι → α × α) (w : γ → τ) (h b D : ℕ) :=
  RunLists.Test I (w ∘ q) e (Below q r) h b D

theorem Repeated.sub (a : Repeated I q r e w h b D) (s : J ⊆ I) :
    Repeated J q r e w h b D :=
  RunLists.Test.sub a s

theorem Repeated.lower (a : Repeated I q r e w h b D) (g : ∀ i ∈ I, p i ≤ r i) :
    Repeated I q p e w h b D :=
  fun sz t => a sz (t.weak (Subset.refl I) (fun _ _ _ mj _ l => le_trans l (g _ mj)))

theorem Repeated.ends [Fintype γ] [Fintype α] (a : Repeated I q r e w h b D)
    (tree : Tree γ F) (ord : Traversal w) (sz : I.card ≤ 2^h)
    (cost : RunLists.Cost L h b D N) (g : ∀ i ∈ I, q i ≤ r i)
    (price : units I e r ≤ K) :
    Nonempty (Ends I (w ∘ q) e (Lanes.key I e r q) (N*(2*K)) N) :=
  RunLists.Test.ends a sz cost (Lanes.runs tree ord g e)
    (fun _ _ _ mj _ eq => Lanes.shared g mj eq.symm)
    ((Lanes.cheap tree g e).trans (Nat.mul_le_mul_left 2 price))

end
end Voronoi.PairLists
