import Voronoi.Incidence.Contact

/-!
# The total number of features approaching one point
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}


namespace Cell

variable [Fintype α] [Nonempty α] {C : Cell L} {A : Finset (Cell L)}
variable (c : Allowance (Fintype.card α) d G) (lines : Distinct L)

include c lines in
theorem special_count (q : Listed L x) (f : ∀ C ∈ A, C.Special x) :
    A.card ≤ d^11*weight L x := by
  by_cases h : Good L x
  · have g : A.card ≤ loadAt L x*2 + d^10*weight L x := by
      refine split_count (P:=fun C => C.labels.card = 1) (Q:=fun C => 2 ≤ C.labels.card)
        (fun C _ => by have := card_pos.mpr C.win.nonempty; omega) ?_ ?_
      · intro B s n
        apply singles_at (x:=x) (T:=repeated L x)
        intro C m
        have r := f C (s m)
        obtain ⟨i,a,b⟩ := (r.wanted h).2
        obtain ⟨j,e⟩ := card_eq_one.mp (n C m)
        rw [e,Finset.mem_singleton] at a
        exact ⟨⟨i,b,by rwa [a]⟩,r.reached⟩
      · exact fun _ s n => local_bound L c lines x q _ fun C m => (f C (s m)).charged (n C m)
    have a : 2 + d^10 ≤ d^11 := by
      nlinarith only [show 1 ≤ d^10 from one_le_pow₀ c.pos,Nat.mul_le_mul_right (d^10) c.base]
    rw [← h.price] at g
    exact g.trans (by nlinarith only [Nat.mul_le_mul_right (weight L x) a])
  · have g := approaching c lines (x:=x) (fun C m => (f C m).reached)
    have u : d^9*3 ≤ d^11 := by
      nlinarith only [Nat.mul_le_mul_right (d^9) c.base,
        Nat.pow_le_pow_right c.pos (by decide : 10 ≤ 11)]
    exact g.trans ((Nat.mul_le_mul_left _ (q.price h)).trans
      ((le_of_eq (mul_assoc _ _ _).symm).trans (Nat.mul_le_mul_right _ u)))

end Cell

end Voronoi.Arbitrary
