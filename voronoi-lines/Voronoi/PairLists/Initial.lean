import Voronoi.PairLists.Stock

/-!
# Acquiring both long records from the three initial lists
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

theorem obtain_stock (tree : Tree γ F) (ord : Walks w w') (ok : c₀.Valid I)
    (size : I.card ≤ 2^h) (begins : ∀ i ∈ I, p i ≤ q i) (endAt : ∀ i ∈ I, q i ≤ r i)
    (wide : ∀ b, Provides I q r (c₀.pair b) w w' N) (cost : RunLists.Cost L h b D N)
    (long : ∀ c, Repeated I p r (c₀.long c) w h b D) :
    ∃ J ⊆ I, I.card ≤ c₀.width I * Double.setup N + J.card ∧
      ∃ A, Stock J c₀ w p r A h (c₀.width I*N) N := by
  let serve (b) := (wide b (Subset.refl I) (Double.width I c₀ b)).some
  have offer (b) := (serve b).offer ord endAt
  obtain ⟨J,j,y,g⟩ := Tickets.thin ok (fun _ _ => fun _ _ h t => tree.chain h t)
    endAt (offer none) (offer (some false)) (offer (some true))
  have low (c) (i) (m : i ∈ J) : q i ≤ (serve (some c)).cell i := by
    cases c
    · exact not_not.mp (g _ m).2.1
    exact not_not.mp (g _ m).2.2
  exact ⟨J,j,y.trans_eq (by unfold Double.setup; ring),fun c => (serve (some c)).cell,
    (card_le_card j).trans size,fun c => (units_sub j _ _).trans (serve (some c)).size,
    fun c _ m => (begins _ (j m)).trans (low c _ m),
    fun c _ m => (serve (some c)).last endAt (j m),
    b,D,L,cost,fun c => Repeated.sub (long c) j⟩

end
end Voronoi.PairLists
