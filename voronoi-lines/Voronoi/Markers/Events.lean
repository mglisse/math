import Voronoi.Markers.Links

/-!
# A stored contact between two visits to a short pair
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

def Witness (S : Sample R3 χ) (x y : ↥S.M → S.label) (i j k : ↥S.M) :=
  x j = x i ∧ Between S i.val j.val k.val (x i) (y i) (y j)

theorem Times.separated (w : Times S A r) (hi : i ∈ A) (hj : j ∈ A) (e : r i < r j) :
    2*S.r i.val ≤ S.r j.val := by
  linarith only [w.gap hi hj e,S.positive_r _ i.property]

namespace Column
variable (p : Column S a t A n b r x y z u g o o')
include p
variable (M : ListOn A (keyOf S x z u b) r (span S x y) B)
include M

theorem top (hi : i ∈ A) (hk : k ∈ A) (l : Link S t x y i k)
    (e : r i < r k) (v : b k < b i) : ∃ j ∈ B, Witness S x y i j k := by
  obtain ⟨j,hj,h,high,w⟩ := M.up i hi
  have d := M.sub hj
  have m := high i hi rfl
  have f₁ : r j < r k := by
    by_contra! h₁
    exact e.not_ge (p.exclude hi d hk h (e.trans_le h₁) (.inl l) v h₁)
  obtain ⟨c,q,u₁,β,_⟩ := key_iff.mp h
  have a₀ := p.entry j d
  have b₀ := p.entry k hk
  rw [c,q,β] at a₀
  rw [l.left,l.right] at b₀
  refine ⟨j,hj,c,Beacons.early (p.entry i hi) a₀ b₀ (p.mono hi hk v.le)
    (p.same hi d c u₁) l.first ?_ (.inl (p.times.separated d hk f₁))⟩
  rcases m.eq_or_lt with g|g
  · have s₁ := w g
    unfold span at s₁
    rw [c] at s₁
    exact Or.inr s₁
  exact Or.inl (p.times.separated hi d g)

theorem bottom (hi : i ∈ A) (hk : k ∈ A) (l : Link S t x y i k)
    (e : r i < r k) (v : b i ≤ b k) (a₀ : b i ≠ b k ∨ Again S t A b r x y k) :
    ∃ j ∈ B, Witness S x y i j k := by
  have low (j) (hj : j ∈ A) (h : keyOf S x z u b j = keyOf S x z u b k) :
      r i ≤ r j := by
    rcases a₀ with w|w
    · by_contra! no
      have m := v.lt_of_ne w
      rw [← (key_iff.mp h).2.2.2.1] at m
      exact no.not_ge (p.exclude hj hk hi h.symm (no.trans e) (.inr l.symm) m e.le)
    exact e.le.trans (p.first hk hj h w)
  obtain ⟨j,hj,h,low₀,m,w⟩ := M.down k hk _ e low
  obtain ⟨c,q,u₁,β,_⟩ := key_iff.mp h
  have d := M.sub hj
  have j₀ := p.entry j d
  rw [c,q,β] at j₀
  have i₀ := p.entry i hi
  rw [← l.left,← l.right] at i₀
  refine ⟨j,hj,c.trans l.left,?_⟩
  rw [← l.left,← l.right]
  refine Beacons.late (p.entry k hk) j₀ i₀ (p.mono hk hi v)
    (p.same hk d c u₁) l.symm.first (.inl (p.times.separated hi d low₀)) ?_
  rcases m.eq_or_lt with g|g
  · have s₁ := w g.symm
    unfold span at s₁
    rw [c] at s₁
    exact Or.inr s₁
  exact Or.inl (p.times.separated d hk g)

theorem witness (hi : i ∈ A) (hk : k ∈ A) (l : Link S t x y i k)
    (e : r i < r k) (w : b i ≠ b k ∨ Again S t A b r x y k) :
    ∃ j ∈ B, Witness S x y i j k := by
  rcases lt_or_ge (b k) (b i) with h|h
  · exact p.top M hi hk l e h
  exact p.bottom M hi hk l e h w

end Column

end
end Voronoi.Markers
