import Voronoi.SpotLists.Colors

/-!
# A constant number of compatible contact orders
-/

namespace Voronoi.SpotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors Orders.Space Spots Tickets CellLists
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}

def Uses (A : Finset R3) (w : R3 → ℕ) :=
  ∃ (f : Anchors.Grid A) (s : ℕ) (small : s < 4) (flags : ℕ → R3 → Bool),
    Compatible (Spots.parts f small flags) 0 w

theorem layouts (p : Spatial.Packing R3 8 B) (q : Spatial.Packing R3 (2*16^4+2) D)
    (pack : Spatial.Packing R3 (200*(4*16^4)+2) F) (large : 512 ≤ 16^4 * ε)
    (full : ∀ i ∈ I, (feet S i).Nonempty) (sub : ∀ i ∈ I, feet S i ⊆ A)
    (pos : ∀ i ∈ I, 0 < Spatial.width (feet S i)) :
    ∃ c : Finset S.label → Palette B 4 D, ∀ h,
      ∃ l : Layout A (I.filter fun i => c i = h) (feet S) ε F, Uses A l.rank := by
  obtain ⟨g,c,u⟩ := Spots.colors A p (by decide : 0 < 4) q full sub pos
  refine ⟨c,fun a => ?_⟩
  let T := I.filter fun i => c i = a
  have v (i) (m : i ∈ T) : Chosen (g a.1) 4 a.2.1 a.2.2 (feet S i) := by
    rw [← (mem_filter.mp m).2]
    exact u _ (mem_filter.mp m).1
  obtain ⟨l,t⟩ := colored a.2.1.isLt pack large (fun i m => full _ (mem_filter.mp m).1)
    (fun i m => sub _ (mem_filter.mp m).1) v
  exact ⟨l,_,_,_,_,t⟩

end
end Voronoi.SpotLists
