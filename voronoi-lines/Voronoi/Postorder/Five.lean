import Voronoi.Timeline.Partition

/-!
# At most four common blocks for two different labels
-/

namespace Voronoi.Postorder

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {V : Finset α} {T : Finset ι} {U : Finset ℕ}
variable {r : α → ℕ} {S : α → Finset ι} {z : ι → ℕ}
variable {x y : α} {i j k l t : ι} {a b d m n h u v : ℕ}

/-- The order on the labels only breaks symmetry. The pattern reads
`x y x x y`, with the first three and the last two places allowed to
coincide within their own group. -/
def Avoid (V : Finset α) (r : α → ℕ) (S : α → Finset ι) : Prop :=
  ∀ ⦃x y⦄, x ∈ V → y ∈ V → x ≠ y → r x ≤ r y →
    ∀ ⦃i j k l t⦄, i ∈ S x → j ∈ S y → k ∈ S x → l ∈ S x → t ∈ S y →
      i ≤ j → j ≤ k → k < l → l ≤ t → False

def OnTimes (V : Finset α) (S : α → Finset ι) (T : Finset ι) : Prop :=
  ∀ ⦃x⦄, x ∈ V → S x ⊆ T

theorem Avoid.localize (av : Avoid V r S) (W : Finset α) (sub : W ⊆ V)
    (Q : α → Finset ι) (q : ∀ x ∈ W, Q x ⊆ S x) : Avoid W r Q :=
  fun x y a b c d _ _ _ _ _ i j k l t =>
    av (sub a) (sub b) c d (q x a i) (q y b j) (q x a k) (q x a l) (q y b t)

theorem Avoid.five (av : Avoid V r S) (sub : OnTimes V S T)
    (p : Blocks T U z) (m : x ∈ V) (n : y ∈ V) (ne : x ≠ y) (lt : r x ≤ r y)
    {A : Finset ℕ} (a : A ∈ (contract z S x).powersetCard 5)
    (b : A ∈ (contract z S y).powersetCard 5) : False := by
  obtain ⟨sx,h⟩ := mem_powersetCard.mp a
  obtain ⟨sy,_⟩ := mem_powersetCard.mp b
  let f := A.orderEmbOfFin h
  have mx (i : Fin 5) : ∃ t ∈ S x, z t = f i :=
    mem_image.mp (sx (A.orderEmbOfFin_mem h i))
  have my (i : Fin 5) : ∃ t ∈ S y, z t = f i :=
    mem_image.mp (sy (A.orderEmbOfFin_mem h i))
  obtain ⟨i,mi,ei⟩ := mx 0
  obtain ⟨j,mj,ej⟩ := my 1
  obtain ⟨k,mk,ek⟩ := mx 2
  obtain ⟨l,ml,el⟩ := mx 3
  obtain ⟨t,mt,et⟩ := my 4
  apply av m n ne lt mi mj mk ml mt
  · exact (p.less (sub m mi) (sub n mj) (by rw [ei,ej]; exact f.strictMono (by decide))).le
  · exact (p.less (sub n mj) (sub m mk) (by rw [ej,ek]; exact f.strictMono (by decide))).le
  · exact p.less (sub m mk) (sub m ml) (by rw [ek,el]; exact f.strictMono (by decide))
  · exact (p.less (sub m ml) (sub n mt) (by rw [el,et]; exact f.strictMono (by decide))).le

private theorem cost (n : ℕ) : n ≤ 4 + n.choose 5 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 4 ≤ n
    · have l := Nat.choose_pos h
      rw [show 5 = Nat.succ 4 by decide,Nat.choose_succ_succ]
      change n+1 ≤ 4+(n.choose 4+n.choose 5)
      omega
    · omega

/-- Count just one appearance per occupied block of each label. -/
theorem Avoid.blocks (av : Avoid V r S) (sub : OnTimes V S T)
    (p : Blocks T U z) :
    ∑ x ∈ V, (contract z S x).card ≤ 4*V.card + U.card^5 := by
  let F := fun x => (contract z S x).powersetCard 5
  have d : (↑V : Set α).PairwiseDisjoint F := by
    intro x m y n ne
    refine disjoint_left.mpr fun A a b => ?_
    rcases le_total (r x) (r y) with l | l
    · exact av.five sub p m n ne l a b
    · exact av.five sub p n m ne.symm l b a
  have e : V.biUnion F ⊆ U.powersetCard 5 := by
    intro A m
    obtain ⟨x,mx,h⟩ := mem_biUnion.mp m
    obtain ⟨i,j⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨i.trans (p.image (sub mx)),j⟩
  calc
    _ ≤ ∑ x ∈ V, (4+(F x).card) := sum_le_sum fun x _ => by
      simpa only [F,card_powersetCard] using cost (contract z S x).card
    _ = 4*V.card+(V.biUnion F).card := by
      rw [sum_add_distrib,card_biUnion d,sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := Nat.add_le_add_left ((card_le_card e).trans
      ((card_powersetCard 5 U).le.trans (Nat.choose_le_pow _ _))) _

end
end Voronoi.Postorder
