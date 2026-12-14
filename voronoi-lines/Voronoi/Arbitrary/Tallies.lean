import Voronoi.Arbitrary.ShortPaths
import Voronoi.Arbitrary.Network

/-!
# Counting pairs and points with at least three winning labels on a sphere
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {Y : Finset R3} {Z : Rep α → R3} {K : Finset α}

def Visible (L : α → Site R3) (x : R3) (t : ℝ) (S : Finset α) :=
  S.card = 2 ∧ ∃ y, dist y x = t ∧ Exact L S y

noncomputable def group (L : α → Site R3) (K : Finset α) (y : R3) :=
  K ∩ winners L y

theorem group_sub : group L K y ⊆ K := inter_subset_left

theorem group_win : group L K y ⊆ winners L y := inter_subset_right

variable [Nonempty α]

theorem Link.pairs {A : Finset (Finset α)} (l : Link L x t Z)
    (c : Allowance (Fintype.card α) d G)
    (h : ∀ S ∈ A, S ⊆ K ∧ Visible L x t S) : A.card ≤ 2*d*K.card := by
  choose! f g using fun S m => (h S m).2.2
  have pick : Selected L x t (A.image f) (winners L) := by
    intro y m
    obtain ⟨S,u,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := g S u
    have e : (winners L (f S)).card = 2 := by rw [winners_eq b,(h S u).2.1]
    exact ⟨e.le.trans (by decide),fun _ z => ⟨a,e.ge,z⟩⟩
  obtain ⟨out,n,w⟩ := pick.orient c l
  apply le_trans _ (Short.pairs_size n K)
  apply Finset.card_le_card
  intro S m
  have r := w (f S) (mem_image_of_mem f m)
  rw [winners_eq (g S m).2] at r
  exact Short.pair_in (f:=key L x (f S)) (fun _ => rfl) (h S m).1 (h S m).2.1 r

/-- Select three winners per point. The drawing counts the possible triples
and the plane obstruction bounds their multiplicities. -/
theorem Link.triples (l : Link L x t Z) (c : Allowance (Fintype.card α) d G)
    (h : ∀ y ∈ Y, dist y x = t ∧ 3 ≤ (group L K y).card) : Y.card ≤ 32*d^2*K.card := by
  choose! F sub n using fun y (m : y ∈ Y) => exists_subset_card_eq (h y m).2
  have pick : Selected L x t Y F := by
    intro y m
    have g : 2 ≤ mult L y := (by decide : 2 ≤ 3).trans
      ((h y m).2.trans (Finset.card_le_card group_win))
    exact ⟨(n y m).le,fun _ a => ⟨(h y m).1,g,group_win (sub y m a)⟩⟩
  obtain ⟨out,s,w⟩ := pick.orient c l
  have in_triples (y) (m : y ∈ Y) : F y ∈ Short.triples K out :=
    Short.triple_in (f:=key L x y) (fun _ => rfl) ((sub y m).trans group_sub) (n y m) (w y m)
  have size := (Finset.card_le_card (Finset.image_subset_iff.mpr in_triples)).trans
    (Short.triples_size s K)
  have p (U) (m : U ∈ Y.image F) : (Y.filter fun y => F y = U).card ≤ 16 := by
    obtain ⟨v,q,rfl⟩ := mem_image.mp m
    apply l.fixed_triple (n v q)
    intro y z
    obtain ⟨a,b⟩ := mem_filter.mp z
    exact ⟨(h y a).1,by rw [← b]; exact (sub y a).trans group_win⟩
  exact ((pay_image F p).trans (Nat.mul_le_mul_right _ size)).trans_eq (by ring)

end Voronoi.Arbitrary
