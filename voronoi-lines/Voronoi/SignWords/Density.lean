import Voronoi.SignWords.Count

/-!
# A single exponential bound with boundedly many changes
-/

namespace Voronoi.SignWords

open Finset ThomCuts
open scoped Classical
noncomputable section

variable {ι : Type} {W U J : Finset ι} {C : Finset ℝ} {a : ℝ} {H : ι → ℝ}
variable {i j : ι} {m b n : ℕ} {P : ι → Prop}

open Fast Compression Homogeneous

variable {α β : Type} {V : Bool → α → β} {E : Finset α} {D : ι → α → ℕ}
variable {M r k : ℕ}

def Ordered (V : Bool → α → β) (E : Finset α) (W : Finset ι) (D : ι → α → ℕ)
    (H : ι → ℝ) (m : ℕ) :=
  ∀ a e, e ∈ E → ∀ f, f ∈ E → e ≠ f → V a e = V a f →
    ∃ Q : ℝ → Prop, Changes m Q ∧ ∀ i ∈ W, earlier (D i) e f ↔ Q (H i)

theorem few (p : Ordered V E W D H m) (u : U ⊆ W) (v : U.card ≤ b) :
    OrderedLayers.Few V E U D (fun _ => 0) (count b m) := by
  intro a S q
  refine ⟨_,cap H v m,?_⟩
  intro x l y w t
  obtain ⟨_,c,h⟩ := p _ _ (q.sub l) _ (q.sub w) (Cohesion.unequal t) (q.center l w)
  exact covered H U c (fun _ g => h _ (u g))

def expense (k r m : ℕ) :=
  let b := OrderedLayers.rounds k r
  OrderedLayers.cost b r (count b m)

theorem density (p : Ordered V E W D H m) (s : M ≤ Towers.tower r)
    (many : OrderedLayers.rounds k r ≤ W.card)
    (test : Safe V E W D (22*r+5) k (11*r+1) M) :
    ThinAt V E (expense k r m) := by
  obtain ⟨U,u,z⟩ := exists_subset_card_eq many
  exact OrderedLayers.count s (few p u z.le) z.ge (test.sub u Subset.rfl)

end
end Voronoi.SignWords
