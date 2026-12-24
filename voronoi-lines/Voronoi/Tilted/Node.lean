import Voronoi.Tilted.Kinds
import Voronoi.Tilted.Tree
import Voronoi.Tilted.Color

/-!
# Bounding the number of colors at a node
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p₀ q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}

variable {e : S.label × S.label}
variable (p : Data S a t) (r : Range S a m b)
variable (s : ∀ i, Track S t i.val (p₁ i) (q₁ i)) (c₀ : Colors S m b z₀)
include p r s c₀

theorem palette (e : S.label × S.label) (Z : Node f) (w : Kind) :
    ∃ B : Finset ℕ, B.card ≤ 2*m+24 ∧ ∀ i : ↥S.M, visits S p₁ q₁ e Z i →
      kind S Z.radius i.val e.1 e.2 = w → ∀ T ⊆ i.val, 3 ≤ T.card → z₀ i.val T ∈ B := by
  let V := univ.filter (fun i : ↥S.M => visits S p₁ q₁ e Z i ∧
    kind S Z.radius i.val e.1 e.2 = w)
  rcases V.eq_empty_or_nonempty with h|h
  · refine ⟨∅,by simp,?_⟩
    intro i l k
    exact False.elim (notMem_empty i (h ▸ (mem_filter.mpr ⟨mem_univ i,l,k⟩ : i ∈ V)))
  obtain ⟨i,mi,low⟩ := V.exists_min_image (fun i => b i.val) h
  obtain ⟨d,u⟩ := (mem_filter.mp mi).2
  refine ⟨Icc (b i.val-2) (b i.val+2*m+21),by rw [Nat.card_Icc]; omega,?_⟩
  intro j l k T sub sz
  obtain ⟨i₀,i₁,i₂⟩ := mem_two.mp d.1
  obtain ⟨j₀,j₁,j₂⟩ := mem_two.mp l.1
  have v := ((s i).localize d.2.1 d.2.2).meeting p r ((s j).localize l.2.1 l.2.2)
    ⟨i.property,i₀,i₁,i₂.ne⟩ ⟨j.property,j₀,j₁,j₂.ne⟩ (u.trans k.symm)
  have a₀ := c₀.first _ j.property T sub sz
  have a₁ := c₀.last _ j.property T sub sz
  have n : b i.val ≤ b j.val := low j (mem_filter.mpr ⟨mem_univ j,l,k⟩)
  exact mem_Icc.mpr (by omega)

def budget (m : ℕ) := 16*(4*(2*m+24))+1

theorem overlap :
    Branches.Overlap (fun i : ↥S.M => i.val) p₁ q₁ (tag S z₀) (budget m) := by
  intro e Z W h
  choose B cnt loc using palette p r s c₀ e Z
  let A := univ (α:=Finset (Fin (S.k+2)))
  have cap : A.card ≤ 16 := by
    rw [show A = univ by rfl,card_univ,Fintype.card_finset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show S.k+2 ≤ 4 by have := S.small; omega)
  have cover : W ⊆ insert none ((A ×ˢ (univ.biUnion B)).image some) := by
    intro c b
    obtain ⟨i,T,⟨g,_,rfl⟩,e₀,x,y⟩ := h c b
    obtain ⟨a,l,d⟩ := mem_two.mp e₀
    unfold Powers.tag Subsets.tag
    split
    next n =>
      have u := loc _ i ⟨mem_two.mpr ⟨g a,g l,d⟩,x,y⟩ rfl T g n
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,
        mem_biUnion.mpr ⟨_,mem_univ _,u⟩⟩))
    next => exact mem_insert_self _ _
  refine (card_le_card cover).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans ?_) _))
  rw [card_product]
  exact Nat.mul_le_mul cap ((card_biUnion_le_card_mul univ B (2*m+24)
    (fun w _ => cnt w)).trans (Nat.mul_le_mul_right _ (by decide)))

omit s c₀ in
theorem cover : Cover S t (budget m) := by
  obtain ⟨X₀,f,P,Q,s₀⟩ := tree p.routes
  obtain ⟨z,e⟩ := colors p r
  exact ⟨_,_,plan p.routes,X₀,f,P,Q,z,fun i => (s₀ i).scan,e.valid,overlap p r s₀ e⟩

end
end Voronoi.Tilted
