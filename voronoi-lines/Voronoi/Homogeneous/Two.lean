import Voronoi.Homogeneous.Divide

/-!
# Splitting stars on both sides
-/

namespace Voronoi.Homogeneous

open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {S T E F : Finset α} {R P : α → α → Prop}
variable {W J : Finset ι} {C : ι → α → α → Prop}
variable {m n h d b k i : ℕ} {a : Bool} {v : α → β} {V : Bool → α → β}
variable {e f g x y z : α}
variable {A : Bool → ι → α → α → Prop} {U : Bool → α → Finset α}
variable {L : Bool → Finset ι}

def vertices (V : Bool → α → β) (E : Finset α) :=
  (E.image (V false)).card + (E.image (V true)).card


theorem vertex_formula [d : DecidableEq β] (V : Bool → α → β) (E : Finset α) :
    vertices V E = (E.image (V false)).card + (E.image (V true)).card := by
  unfold vertices
  rw [Subsingleton.elim d (fun x y => Classical.propDecidable (x = y))]

theorem vertices_mono (V : Bool → α → β) (s : F ⊆ E) : vertices V F ≤ vertices V E :=
  Nat.add_le_add (card_le_card (image_mono _ s)) (card_le_card (image_mono _ s))

theorem both (V : Bool → α → β) (p : ∀ a i, i ∈ W → Strict E (A a i))
    (hw : W.card ≤ b) (m : ℕ) :
    ∃ F ⊆ E, ∃ U : Bool → α → Finset α, (∀ a, Named (V a) E F (A a) W (U a)) ∧
      E.card ≤ F.card + threshold b m * vertices V E ∧
      m*vertices U F ≤ 2*E.card := by
  obtain ⟨S,u,f,q,y,j⟩ := divide (V false) (p false) hw m
  obtain ⟨T,v,g,r,z,k⟩ := divide (V true) (p true) hw m
  let Z : Bool → α → Finset α := fun a => if a then g else f
  refine ⟨S ∩ T,(inter_subset_left.trans u),Z,?_,?_,?_⟩
  · intro a e h
    cases a
    · exact q (mem_inter.mp h).1
    exact r (mem_inter.mp h).2
  · unfold vertices
    rw [Nat.mul_add]
    have l := card_inter_add_card_union S T
    have d := card_le_card (union_subset u v)
    omega
  · rw [vertex_formula,Nat.mul_add,two_mul]
    exact Nat.add_le_add
      ((Nat.mul_le_mul_left m (card_le_card (image_mono f inter_subset_left))).trans j)
      ((Nat.mul_le_mul_left m (card_le_card (image_mono g inter_subset_right))).trans k)

def words (b : ℕ) := 2^b*2^b
def blockSize (b d : ℕ) := 4 * (words b * d)
def loss (b d : ℕ) := 2 * threshold b (blockSize b d)

theorem enough (s : loss b d * n < m)
    (u : m ≤ h + threshold b (blockSize b d) * n)
    (v : blockSize b d * k ≤ 2*m) :
    words b * (d*k) < h := by
  unfold loss at s
  rw [Nat.mul_assoc] at s
  unfold blockSize at v
  rw [Nat.mul_assoc,Nat.mul_assoc] at v
  omega

end
end Voronoi.Homogeneous
