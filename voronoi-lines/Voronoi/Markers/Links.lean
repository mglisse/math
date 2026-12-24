import Voronoi.Markers.Cost

/-!
# Translating the radius obstruction to a condition on ordered bands
-/

namespace Voronoi.Markers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}

/-- The two short pairs are identical, and the short length at
each fits into the neighborhood of the other. -/
structure Link (S : Sample R3 χ) (t : Finset S.label → ℝ)
    (x y : ↥S.M → S.label) (i k : ↥S.M) : Prop where
  left : x k = x i
  right : y k = y i
  first : Near S t i.val k.val (x i) (y i) (y i)
  last : Near S t i.val k.val (y i) (x i) (x i)

theorem Link.flip (h : Link S t x y i k) : Link S t y x i k :=
  ⟨h.right,h.left,h.last,h.first⟩

theorem Link.symm (h : Link S t x y i k) : Link S t x y k i := by
  refine ⟨h.left.symm,h.right.symm,?_,?_⟩ <;> rw [h.left,h.right]
  · exact h.first.symm
  exact h.last.symm

def Again (S : Sample R3 χ) (t : Finset S.label → ℝ) (A : Finset ↥S.M)
    (b : ↥S.M → ℕ) (r : ↥S.M → ℤ) (x y : ↥S.M → S.label) (i : ↥S.M) :=
  ∃ k ∈ A, Link S t x y i k ∧ b k < b i ∧ r i = r k

theorem Again.flip (h : Again S t A b r x y i) : Again S t A b r y x i := by
  obtain ⟨k,d,l,a₀,t₀⟩ := h
  exact ⟨k,d,l.flip,a₀,t₀⟩

namespace Column
variable (p : Column S a t A n b r x y z u g o o')
include p

theorem mono (hi : i ∈ A) (hk : k ∈ A) (e : b k ≤ b i) :
    Tables.power n (b k) ≤ Tables.power n (b i) := by
  rcases e.eq_or_lt with l|l
  · rw [l]
  exact ((le_self_pow₀ (p.entry _ hk).one (by decide : (4:ℕ) ≠ 0)).trans
    (p.bands.gap k hk i hi l)).trans
      (le_self_pow₀ (one_le_ceiling _) (Nat.ne_of_gt p.bands.pos))

theorem exclude (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (e : keyOf S x z u b j = keyOf S x z u b i) (d : r i < r j)
    (w : Link S t x y i k ∨ Link S t x y j k)
    (h : b k < b i) (l : r k ≤ r j) : r k ≤ r i := by
  by_contra! no
  obtain ⟨c,m,u₀,q,t₀⟩ := key_iff.mp e
  have v := p.entry j hj
  rw [c,m,q] at v
  have r₁ := p.entry k hk
  have a₀ : x k = x i := w.elim Link.left (fun g => g.left.trans c)
  rw [a₀] at r₁
  have ret : Return S t i.val j.val k.val (x i) (y i) (y j) (y k) := by
    rcases w with f₀|f₀
    · exact .inl ⟨f₀.right,by rw [f₀.right]; exact f₀.first⟩
    exact .inr ⟨f₀.right,by rw [← c,f₀.right]; exact f₀.first⟩
  rw [q,u₀] at t₀
  have atj := p.placed j hj
  rw [u₀] at atj
  exact Beacons.exclude (p.entry i hi) v r₁ (p.same hi hj c u₀)
    (p.times.gap hi hj d) (p.mono hi hk h.le) ret (p.thin i hi) (p.bands.gap _ hk _ hi h)
    (p.placed i hi) atj t₀ (p.times.gap hi hk no) (p.times.atMost _ _ l)

theorem first (hi : i ∈ A) (hj : j ∈ A)
    (e : keyOf S x z u b j = keyOf S x z u b i)
    (w : Again S t A b r x y i) : r i ≤ r j := by
  by_contra! h
  obtain ⟨k,hk,L,d,s'⟩ := w
  rw [← (key_iff.mp e).2.2.2.1] at d
  exact h.not_ge (s'.le.trans (p.exclude hj hi hk e.symm h (.inr L) d s'.ge))

end Column

end
end Voronoi.Markers
