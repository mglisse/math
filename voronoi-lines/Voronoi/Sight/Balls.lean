import Voronoi.Sight.Lookup
import Voronoi.Views.Cover

/-!
# Counting disjoint balls before using the approximate normals
-/

namespace Voronoi.Sight

open Origins Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition
variable [Fintype α]
variable {X : Type} {V : ι → X}
variable [PseudoMetricSpace X] {y : ι → X} {ρ : ι → ℝ}

/-- The order on the selected normals must pay for any disjoint
selection. Disjointness is required only within each pair and band. -/
def DisjointTest (I : Finset ι) (a : Trio ι α) (f : ι → β)
    (y : ι → X) (ρ : ι → ℝ) (h N : ℕ) :=
  (∀ i ∈ I, 0 ≤ ρ i) ∧ ∀ J ⊆ I, Views.Apart J (fun i => (a.short i,f i)) y ρ →
    Select J N (Stage a h N)

/-- The chosen representative simultaneously pays for the pair
with its band and the pair with its center. -/
theorem centers (test : DisjointTest I a f y ρ h N) (ok : a.Valid I) (sz : I.card ≤ 2^h) :
    ∃ V : ι → X, (∀ i ∈ I, dist (V i) (y i) ≤ 2*ρ i) ∧
      units I a.short f ≤ a.width I*(firstCost N*N) ∧
      units I a.short V ≤ a.width I*(firstCost N*N) := by
  letI : DecidableEq ((α × α) × β) := fun _ _ => Classical.propDecidable _
  let key (i) := (a.short i,f i)
  obtain ⟨V,l,c,d⟩ := Views.records I key y ρ test.1 (a.width I*(firstCost N*N))
    (fun J j b => (chosen (test.2 J j b) (ok.sub j) ((card_le_card j).trans sz)).trans
      (Nat.mul_le_mul_right _ (Trio.width_sub j _)))
  refine ⟨V,l,(store (f:=key) (fun _ _ _ _ h => h)).trans c,(store ?_).trans d⟩
  intro i m j n v
  obtain ⟨e,g⟩ := Prod.mk.inj v
  exact Prod.ext (Prod.mk.inj e).1 g

/-- Either the short name already gives the approximate normal
and the radius band, or the disjoint test supplies both. -/
def SupplyTest (I : Finset ι) (a : Trio ι α) (k : ι → κ) (f : ι → β)
    (y : ι → X) (ρ : ι → ℝ) (h N : ℕ) :=
  (∃ V : ι → X, (∀ i ∈ I, dist (V i) (y i) ≤ 2*ρ i) ∧
    units I a.short f ≤ units I a.short k * N ∧
    units I a.short V ≤ units I a.short k * N) ∨ DisjointTest I a f y ρ h N

def cap (N : ℕ) := 1+N+firstCost N*N

theorem cap_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => cap (u h)) :=
  ((Small.const 1).add a).add ((first_small a).mul a)

theorem supply (p : ι → γ) (test : SupplyTest I a k f y ρ h N) (ok : a.Valid I)
    (sz : I.card ≤ 2^h) :
    ∃ V : ι → X, (∀ i ∈ I, dist (V i) (y i) ≤ 2*ρ i) ∧
      units I a.short f ≤ price I a k p * cap N ∧
      units I a.short V ≤ price I a k p * cap N := by
  rcases test with ⟨v,l,f,c⟩|t
  · have s : units I a.short k * N ≤ price I a k p * cap N :=
      Nat.mul_le_mul (by unfold price; omega) (by unfold cap; omega)
    exact ⟨v,l,f.trans s,c.trans s⟩
  obtain ⟨v,l,f,c⟩ := centers t ok sz
  have s := Nat.mul_le_mul (width_le I a k p) (by unfold cap; omega : firstCost N*N ≤ cap N)
  exact ⟨v,l,f.trans s,c.trans s⟩

end
end Voronoi.Sight
