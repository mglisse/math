import Voronoi.Guides.Plot

/-!
# Length gaps between nearby returns
-/

namespace Voronoi.Guides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {p q : ↥S.M → Node f} {T : Finset ℕ} {a₁ a₂ : ℕ} {c : ℝ} {Y : R3}

variable (d : Column S a t A n b r x y z u g o o')
include d

theorem shared (hi : i ∈ A) (hk : k ∈ A) (l : Link S t x y i k) :
    ∃ C H, Barriers.End S a i.val (x i) (y i) C H g o o' ∧
      Barriers.End S a k.val (x i) (y i) C H g o o' ∧
      10*‖S.Q k.val (x i)-S.Q i.val (x i)‖ ≤ C := by
  have p := d.entry i hi
  have q := d.entry k hk
  rw [l.left,l.right] at q
  rcases le_total (b k) (b i) with e|e
  · have m := p.close l.first
    exact ⟨_,_,p.single.toEnd,p.single.transfer (p.neighbor q l.first (d.mono hi hk e))
      q.sign q.way m,m⟩
  have m := q.close l.first.symm
  exact ⟨_,_,q.single.transfer (q.neighbor p l.first.symm (d.mono hk hi e))
    p.sign p.way m,q.single.toEnd,by rwa [norm_sub_rev]⟩

theorem jump (hi : i ∈ A) (hk : k ∈ A) (l : Link S t x y i k) (h : r i < r k) :
    100 * Markers.span S x y i ≤ Markers.span S x y k := by
  obtain ⟨_,_,p,q,m⟩ := shared d hi hk l
  rw [norm_sub_rev] at m
  have f₁ := q.speed p m
  have t₀ := mul_le_mul_of_nonneg_right (d.times.gap hi hk h) (length_pos p.hit).le
  unfold Markers.span
  rw [l.left,l.right]
  apply le_of_mul_le_mul_left _ (S.positive_r _ i.property)
  linarith only [f₁,t₀,mul_pos (S.positive_r _ i.property) (length_pos p.hit)]

theorem distinct (plot₀ : Plot S B x y q) (sub : B ⊆ A)
    (hi : i ∈ B) (hk : k ∈ B) (l : Link S t x y i k) (h : r i < r k) :
    (q i).radius < (q k).radius := by
  have e := (plot₀ _ hi).near _ (.inl rfl)
  have f₁ := (plot₀ _ hk).near _ (.inl rfl)
  linarith only [jump d (sub hi) (sub hk) l h,e.1,f₁.2.1,(q i).pos]

theorem divides_near (plot₀ : Plot S B x y q) (sub : B ⊆ A)
    (hi : i ∈ B) (hk : k ∈ B) (l : Link S t x y i k) (h : r i < r k)
    (o₀ : Branches.Traversal w) (a₀ : w (q i) ∈ T) (v₀ : Witness S x y i j k) :
    divides (localGuide S w T x y j) (w (q i)) (w (q k)) := by
  apply aimed plot₀ hi hk l v₀ _ o₀ a₀
  have pl : 0 < Markers.span S x y i := (q i).pos.trans_le ((plot₀ _ hi).near _ (.inl rfl)).1
  linarith only [pl,jump d (sub hi) (sub hk) l h]

end
end Voronoi.Guides
