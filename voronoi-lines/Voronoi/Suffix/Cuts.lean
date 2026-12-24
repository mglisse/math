import Voronoi.LastLeaf.Result

/-!
# Connected components of suffixes
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

def step (u : ι → ℕ) (R : ι → ι → Prop) (t : ℕ) (i j : ι) :=
  t ≤ u i ∧ t ≤ u j ∧ R i j

abbrev Path (u : ι → ℕ) (R : ι → ι → Prop) (t : ℕ) :=
  ReflTransGen (step u R t)

theorem one (x : t ≤ u i) (y : t ≤ u j) (r : R i j) :
    Path u R t i j := ReflTransGen.single ⟨x,y,r⟩

theorem flip (a : Symmetric R) (x : Path u R t i j) : Path u R t j i := by
  induction x with
  | refl => exact .refl
  | tail _ l ih => exact (one l.2.1 l.1 (a l.2.2)).trans ih

theorem lower (x : Path u R t i j) (l : s ≤ t) : Path u R s i j := by
  induction x with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨l.trans h.1,l.trans h.2.1,h.2.2⟩

theorem valid (x : Path u R t i j) (g : t ≤ u i) : t ≤ u j := by
  cases x with
  | refl => exact g
  | tail _ h => exact h.2.1

theorem fixed {f : ι → α} (x : Path u R t i j)
    (w : ∀ ⦃k l⦄, t ≤ u k → t ≤ u l → R k l → f k = f l) : f i = f j := by
  induction x with
  | refl => rfl
  | tail _ h ih => exact ih.trans (w h.1 h.2.1 h.2.2)

theorem map {u' : α → ℕ} {r' : α → α → Prop} (x : Path u R t i j) (f : ι → α)
    (w : ∀ ⦃k l⦄, step u R t k l → step u' r' t (f k) (f l)) :
    Path u' r' t (f i) (f j) := by
  induction x with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (w h)

end
end Voronoi.Suffix
