import Voronoi.Markers.All

/-!
# Recording one long pair, one index and one bit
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

def keyOf (S : Sample R3 χ) (x z : ↥S.M → S.label) (u : ↥S.M → Node f)
    (b : ↥S.M → ℕ) (i : ↥S.M) :=
  (record x z u i,b i,Beacons.low (ceiling (b i)) (S.d i.val) (u i).radius)

def span (S : Sample R3 χ) (x y : ↥S.M → S.label) (i : ↥S.M) :=
  length S i.val (x i) (y i)

structure Times (S : Sample R3 χ) (A : Finset ↥S.M) (r : ↥S.M → ℤ) : Prop where
  atMost : ∀ i j, r i ≤ r j → S.r i.val ≤ 2*S.r j.val
  far : ∀ i ∈ A, ∀ j ∈ A, r i < r j → 10^12*S.r i.val ≤ S.r j.val

theorem Times.gap (w : Times S A r) (hi : i ∈ A) (hj : j ∈ A) (e : r i < r j) :
    1000*S.r i.val ≤ S.r j.val := by
  linarith only [w.far _ hi _ hj e,S.positive_r _ i.property]

structure Column (S : Sample R3 χ) (a t : Finset S.label → ℝ) (A : Finset ↥S.M)
    (n : ℕ) (b : ↥S.M → ℕ) (r : ↥S.M → ℤ)
    (x y z : ↥S.M → S.label) (u : ↥S.M → Node f)
    (g : Frame R3) (o o' : Bool) : Prop where
  bands : Bands S a A n b
  thin : ∀ i ∈ A, ceiling (b i)^2*a i.val ≤ 1
  times : Times S A r
  placed : Placed S t A u
  entry : ∀ i ∈ A, Entry S a t i.val (x i) (y i) (z i) (power n (b i)) g o o'

theorem key_iff : keyOf S x z u b i = keyOf S x z u b j ↔
    x i = x j ∧ z i = z j ∧ u i = u j ∧ b i = b j ∧
    Beacons.low (ceiling (b i)) (S.d i.val) (u i).radius = Beacons.low (ceiling (b j)) (S.d j.val) (u j).radius := by
  simp only [keyOf,Prod.mk.injEq,Tables.key,and_assoc]

namespace Column
variable (p : Column S a t A n b r x y z u g o o')
include p

theorem side : Side S a t A n b x y z := by
  refine ⟨fun i e => (p.entry i e).toBoth,?_,?_⟩
  · intro i e j d h
    have q := (p.entry _ d).sign
    rw [h] at q
    exact ⟨g,o,(p.entry _ e).caps,(p.entry _ e).sign,q⟩
  intro i e j d h
  have v := (p.entry _ d).hit.left
  rw [h] at v
  have w := (p.entry _ e).caps
  unfold ShortPairs.angle
  linarith only [w.near _ i.property _ (p.entry _ e).hit.left,w.near _ j.property _ v,
    norm_sub_rev g.T (normal S j.val (x i)),
    norm_sub_le_norm_sub_add_norm_sub (normal S i.val (x i)) g.T (normal S j.val (x i))]

theorem same (hi : i ∈ A) (hj : j ∈ A)
    (h : x j = x i) (e : u j = u i) :
    Near S t i.val j.val (x i) (y i) (y j) := by
  have q := (p.entry j hj).toThin
  have v := p.placed j hj
  rw [h] at q
  rw [e] at v
  exact Beacons.near ⟨(p.entry _ hi).toThin,p.placed _ hi⟩ ⟨q,v⟩

end Column

end
end Voronoi.Markers
