import Voronoi.TwoScales.Images

/-!
# Carrying local colors across the change of labels
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

variable [LinearOrder β] {marks : Finset S.label → Finset β}
variable {U V : Finset β} {A₀ : Finset (Finset β)} {u₀ v₀ : β}
variable {γ : Type} {z₀ : Finset S.label → Finset S.label → γ}
omit [Fintype β]

theorem projected (h : Names S.M π₀ name marks) (a : Hulls.Projects S z₀ m) :
    Spans.Inside (fun i : ↥S.M => marks i.val)
      (fun i U => z₀ i.val (U.image π₀)) m := by
  intro c W b
  have p (U) (s : U ∈ W) : Part S marks U := by
    obtain ⟨i,g,l,_⟩ := b U s
    exact ⟨⟨_,i.property,g⟩,l⟩
  let back := fun U : Finset β => U.image π₀
  have inj : Set.InjOn back (↑W : Set (Finset β)) := by
    intro U u V v e
    exact Subset.antisymm ((p _ u).sub h (p _ v) e.subset) ((p _ v).sub h (p _ u) e.symm.subset)
  have size : (support (W.image back)).card ≤ (support W).card := by
    refine le_trans (card_le_card ?_) (card_image_le (s:=support W) (f:=Prod.map π₀ π₀))
    rintro ⟨x,y⟩ m
    obtain ⟨T,u,z⟩ := mem_biUnion.mp m
    obtain ⟨U,l,rfl⟩ := mem_image.mp u
    obtain ⟨e,k,rfl'⟩ := (p _ l).lift h z
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨_,l,k⟩,rfl'⟩
  rw [← card_image_of_injOn inj]
  refine le_trans (a c _ ?_) (Nat.mul_le_mul_right _ size)
  intro T t
  obtain ⟨U,k,rfl⟩ := mem_image.mp t
  obtain ⟨i,s,n,d⟩ := b U k
  have r := (p _ k).back h
  exact ⟨_,i.property,r.2 _ i.property s,n.trans_eq r.1.symm,d⟩

variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ : ↥S.M → Node f}

def Local (S : Sample R3 χ) (z₀ : Finset S.label → Finset S.label → γ)
    (p q₀ : ↥S.M → Node f) (n : ℕ) :=
  ∀ (e : S.label × S.label) (Z : Node f) (W : Finset γ),
    (∀ c ∈ W, ∃ i : ↥S.M, ∃ T ⊆ i.val, e ∈ two T ∧ z₀ i.val T = c ∧ p i ≤ Z ∧ Z ≤ q₀ i) →
    W.card ≤ n

theorem overlap (h : Names S.M π₀ name marks) (a : Local S z₀ p q₀ n) :
    Branches.Overlap (fun i : ↥S.M => marks i.val) p q₀
      (fun i U => z₀ i.val (U.image π₀)) n := by
  intro e Z W b
  apply a (Prod.map π₀ π₀ e) Z
  intro c m
  obtain ⟨i,U,⟨s,t,u⟩,l,x,y⟩ := b c m
  have r : Part S marks U := ⟨⟨_,i.property,s⟩,t⟩
  obtain ⟨d,k,g⟩ := mem_two.mp l
  exact ⟨i,_,(r.back h).2 i.val i.property s,mem_two.mpr ⟨mem_image_of_mem π₀ d,
    mem_image_of_mem π₀ k,(r.pair h d k g).1⟩,u,x,y⟩

end
end Voronoi.TwoScales
