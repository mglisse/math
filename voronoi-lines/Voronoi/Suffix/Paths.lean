import Voronoi.Suffix.Cuts

/-!
# Representing a suffix component by one of its members
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

/-- Choose one representative, even when the class is a singleton. -/
def rep (R : ι → ι → Prop) (i : ι) : ι := by
  letI : Nonempty ι := ⟨i⟩
  exact Classical.epsilon (R i)

theorem rep_mem (a : R i i) : R i (rep R i) := by
  letI : Nonempty ι := ⟨i⟩
  exact Classical.epsilon_spec (p := R i) ⟨_,a⟩

theorem rep_eq (e : Equivalence R) : rep R i = rep R j ↔ R i j := by
  constructor
  · intro l
    have m := rep_mem (e.refl i)
    rw [l] at m
    exact e.trans m (e.symm (rep_mem (e.refl j)))
  intro r
  have g : R i = R j := by
    funext k
    exact propext ⟨fun h => e.trans (e.symm r) h,e.trans r⟩
  unfold rep
  rw [g]

theorem equiv (a : Symmetric R) (u : ι → ℕ) (t : ℕ) :
    Equivalence (Path u R t) :=
  ⟨fun _ => .refl,fun x => flip a x,ReflTransGen.trans⟩

def tree (u : ι → ℕ) (a : Symmetric R) : Tree u where
  room t := rep (Path u R t)
  earlier := by
    intro i j s t l _ _ h
    exact (rep_eq (equiv a u s)).mpr (lower ((rep_eq (equiv a u t)).mp h) l)

theorem room (a : Symmetric R) :
    (tree u a).room t i = (tree u a).room t j ↔ Path u R t i j :=
  rep_eq (equiv a u t)

end
end Voronoi.Suffix
