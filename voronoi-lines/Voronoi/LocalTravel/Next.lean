import Voronoi.LocalTravel.Tests

/-!
# The comparison for one step in the edge graph
-/

namespace Voronoi.LocalTravel

open Finset Exponent Exponent.Count Nearest Travel Synchrony OffsetOrder OffsetWalks LocalPlanes
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {F : S.label → S.label → Prop} {U V N X : R3} {b n m k l h J q : ℕ}
variable {i j : Fin n} {a a' : Bool} {E : Finset (S.label × S.label)}
variable {e f g : S.label × S.label} {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ} {w : Fin b → Fin n}

theorem adjacent (p : SetUp S σ F R D) (t : Test S V)
    (u : 0 < i.val) (v : i.val + 2 ≤ j.val)
    {e f : Edges F} (h : Meet e.val f.val) (a : Bool) :
    Travel.read V (σ a) (spot S R i e a) + 10000*D i e ≤
      Travel.read V (σ a) (spot S R j f a) := by
  let z : Fin n := ⟨0,by omega⟩
  let m : Fin n := ⟨i.val+1,by omega⟩
  have l : z < i := u
  have b : i < m := Nat.lt_succ_self _
  have g : m < j := v
  rcases h with w|w
  · exact p.local_order t l b g (Or.inl rfl) (Or.inl w) a
  exact p.local_order t l b g (Or.inr rfl) (Or.inr w) a

theorem any_start (p : SetUp S σ F R D) (t : Test S V)
    (e : Edges F) (i : Fin n) (a a' : Bool) :
    Travel.read V (σ a) (spot S R i e a') ≤
      Travel.read V (σ a) (spot S R i e a) + 2*D i e :=
  read_near (p.range i e a' a) t (σ a)

end
end Voronoi.LocalTravel
