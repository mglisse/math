import Voronoi.Markers.Sum

/-!
# One representative of each short pair for each unit charged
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

variable {T V : Finset ↥S.M}

structure Choice (S : Sample R3 χ) (t : Finset S.label → ℝ) (A B : Finset ↥S.M)
    (b : ↥S.M → ℕ) (r : ↥S.M → ℤ) (x y : ↥S.M → S.label) : Prop where
  sub : B ⊆ A
  gap : ∀ i ∈ B, ∀ k ∈ B, Link S t x y i k → r i = r k → i = k
  test : ∀ i ∈ B, ∀ k ∈ B, Link S t x y i k → r i < r k →
    b i ≠ b k ∨ Again S t A b r x y k

theorem Choice.flip (w : Choice S t A B b r x y) : Choice S t A B b r y x :=
  ⟨w.sub,fun i hi k hk h => w.gap i hi k hk h.flip,
    fun i hi k hk h l => (w.test i hi k hk h.flip l).imp_right Again.flip⟩

def Signals (S : Sample R3 χ) (t : Finset S.label → ℝ) (B : Finset ↥S.M)
    (r : ↥S.M → ℤ) (x y : ↥S.M → S.label) (L : ℕ) :=
  ∃ V : Finset ↥S.M, V.card ≤ L ∧ ∀ i ∈ B, ∀ k ∈ B, Link S t x y i k → r i < r k →
    ∃ j ∈ V, Witness S x y i j k

def fee := 3*2

theorem by_band (s : T ⊆ A) (d : ∀ i ∈ T, Again S t A b r x y i) :
    ∃ B, Choice S t A B b r x y ∧ (T.image (bill x y r)).card ≤ B.card := by
  obtain ⟨B,h,j,e⟩ := representatives T (bill x y r)
  refine ⟨B,⟨h.trans s,?_,fun _ _ k hk _ _ => .inr (d k (h hk))⟩,e⟩
  intro i hi k hk l g
  apply j hi hk
  simp only [bill,edge,l.left,l.right,g]

theorem by_size (s : T ⊆ A) (d : ∀ i ∈ T, ¬Again S t A b r x y i) :
    ∃ B, Choice S t A B b r x y ∧ (T.image (bill x y b)).card ≤ B.card := by
  obtain ⟨B,h,j,e⟩ := representatives T (bill x y b)
  have f (i) (hi : i ∈ B) (k) (hk : k ∈ B) (l : Link S t x y i k) (v : b i = b k) :
      i = k := by
    apply j hi hk
    simp only [bill,edge,l.left,l.right,v]
  refine ⟨B,⟨h.trans s,?_,?_⟩,e⟩
  · intro i hi k hk l g
    apply f _ hi _ hk l
    rcases lt_trichotomy (b i) (b k) with a₀|a₀|a₀
    · exact False.elim (d _ (h hk) ⟨i,s (h hi),l.symm,a₀,g.symm⟩)
    · exact a₀
    exact False.elim (d _ (h hi) ⟨k,s (h hk),l,a₀,g⟩)
  intro i hi k hk l g
  exact Or.inl (fun w => g.ne (congrArg r (f _ hi _ hk l w)))

namespace Column
variable (p : Column S a t A n b r x y z u g o o')
include p
variable (pay : Listed A U x z u)
include pay

theorem signals (w : Choice S t A B b r x y) :
    Signals S t B r x y (U.card*fee*3) := by
  obtain ⟨V,h⟩ := Markers.choose A (keyOf S x z u b) r (span S x y)
  refine ⟨V,h.cost.trans (Nat.mul_le_mul_right _ ?_),fun i hi k hk l e =>
    p.witness h (w.sub hi) (w.sub hk) l e (w.test _ hi _ hk l e)⟩
  unfold fee
  convert p.keys pay using 1
  congr!

theorem index_cost (l : T ⊆ A) : (T.image (bill x z b)).card ≤ U.card*fee := by
  refine (Scopes.transfer ?_).trans
    ((card_le_card (image_subset_image l (f:=keyOf S x z u b))).trans (p.keys pay))
  intro i _ j _ e
  obtain ⟨h,g,_,v,_⟩ := key_iff.mp e
  simp only [bill,edge,h,g,v]

theorem band_cost (l : T ⊆ A) (d : ∀ i ∈ T, Again S t A b r x y i) :
    (T.image (bill x z r)).card ≤ U.card*fee := by
  refine (Scopes.transfer ?_).trans
    ((card_le_card (image_subset_image l (f:=keyOf S x z u b))).trans (p.keys pay))
  intro i hi j hj e
  have v := le_antisymm (p.first (l hi) (l hj) e.symm (d _ hi))
    (p.first (l hj) (l hi) e (d _ hj))
  obtain ⟨h,g,_⟩ := key_iff.mp e
  simp only [bill,edge,h,g,v]

end Column

end
end Voronoi.Markers
