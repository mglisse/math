import Voronoi.Incidence.LabelCharges

/-!
# Paying all labels of a continuing feature by one sampled triple
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}


variable [Fintype α] {C : Cell L}

theorem Cell.Kept.full (k : C.Kept) (n : 3 ≤ C.labels.card) (q : C.Top T x) :
    C.labels = T := by
  by_contra v
  have b := (k.proper q v).1
  omega

namespace Entry

variable [Nonempty α] {A : Finset (Entry L)}

def Large (a : Entry L) := a.snd ∈ a.fst.labels ∧ 3 ≤ a.fst.labels.card ∧ a.fst.Kept

/-- A feature with at least three labels contains the common maximum.
There is just one such feature through that point. -/
theorem kept_size (c : Allowance (Fintype.card α) d G) (h : ∀ a ∈ A, Large a) :
    A.card ≤ d^12 * (G * (Fintype.card α)^2) := by
  refine Cell.kept_count c (E:=Sigma.fst) ?_ (fun a m => (h a m).2.2)
  intro T x Y sub top
  refine (one_point (x:=x) (K:=T) ?_).trans (Nat.le_mul_of_pos_left _ (pow_pos c.pos 9))
  intro a m
  obtain ⟨l,n,k⟩ := h a (sub m)
  have q : a.fst.Top T x := top a m
  have eq := k.full n q
  exact ⟨a.fst.closed q.reached (by rw [eq]; exact q.wins),q.subset l⟩

end Entry

end Voronoi.Arbitrary
