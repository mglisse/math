import Voronoi.Powers.Path
import Voronoi.Powers.Color

/-!
# Only a bounded interval of indices can occur at a shared node
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}

variable {e : S.label × S.label}

def visits (S : Sample R3 χ) (p₁ q₁ : ↥S.M → Node f)
    (e : S.label × S.label) (Z₀ : Node f) (i : ↥S.M) :=
  e ∈ two i.val ∧ p₁ i ≤ Z₀ ∧ Z₀ ≤ q₁ i

theorem meeting (h : Bounds S m b₀') (p : Measurements S a t)
    (s : ∀ i, Segment S m b₀' i.val (p₁ i) (q₁ i))
    {i j : ↥S.M} (a₀ : visits S p₁ q₁ e Z₀ i) (a₁ : visits S p₁ q₁ e Z₀ j) :
    b₀' j.val ≤ b₀' i.val+2*m+111 := by
  obtain ⟨x,y,l⟩ := mem_two.mp a₀.1
  obtain ⟨u,v,k⟩ := mem_two.mp a₁.1
  have g {x} (u : x ∈ i.val) := (s i).inside a₀.2.1 a₀.2.2 u
  have b {x} (u : x ∈ j.val) := (s j).inside a₁.2.1 a₁.2.2 u
  have close (z) (w : z ∈ i.val) (r : z ∈ j.val) :
      dist (S.Q i.val z) (S.Q j.val z) ≤ 100*Z₀.radius := by
    linarith only [(g w).2.2,(b r).2.2,dist_triangle_left (S.Q i.val z) (S.Q j.val z) Z₀.center]
  have z := Z₀.pos
  exact h.together p ⟨i.property,x,y,l.ne⟩ ⟨j.property,u,v,k.ne⟩
    (by positivity) (close _ x u) (close _ y v)
    (by linarith only [(b u).1,z]) (by linarith only [(g x).2.1,z])

abbrev tag (S : Sample R3 χ) (z : Finset S.label → Finset S.label → ℕ)
    (i : ↥S.M) := Subsets.tag S z i.val

theorem inside (h : Hulls.Projects S (Subsets.tag S z₀) n) :
    Spans.Inside (fun i : ↥S.M => i.val) (tag S z₀) n := by
  intro c U b
  apply h c
  intro T m
  obtain ⟨i,s,r,l⟩ := b T m
  exact ⟨i.val,i.property,s,r,l⟩

def shades (m : ℕ) := 16*(3*m+114)+1

theorem overlap (h : Bounds S m b₀') (p : Measurements S a t)
    (s : ∀ i, Segment S m b₀' i.val (p₁ i) (q₁ i)) (c₀ : Colors S m b₀' z₀) :
    Branches.Overlap (fun i : ↥S.M => i.val) p₁ q₁ (tag S z₀) (shades m) := by
  intro e t W r
  rcases W.eq_empty_or_nonempty with l|⟨c,mc⟩
  · rw [l,card_empty]; exact Nat.zero_le _
  obtain ⟨i,U,⟨sub,_,_⟩,k,v,w⟩ := r c mc
  let V := univ.filter (visits S p₁ q₁ e t)
  have f : ∀ {i : ↥S.M} {T}, T ⊆ i.val → e ∈ two T → p₁ i ≤ t → t ≤ q₁ i → i ∈ V := by
    intro i T sub e₀ x y
    obtain ⟨a,b,l⟩ := mem_two.mp e₀
    exact mem_filter.mpr ⟨mem_univ _,mem_two.mpr ⟨sub a,sub b,l⟩,x,y⟩
  obtain ⟨j,mj,small⟩ := V.exists_min_image (fun u => b₀' u.val) ⟨i,f sub k v w⟩
  let B := Icc (b₀' j.val-2) (b₀' j.val+3*m+111)
  let A := univ (α:=Finset (Fin (S.k+2)))
  have cap : A.card ≤ 16 := by
    rw [show A = univ by rfl,card_univ,Fintype.card_finset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show S.k+2 ≤ 4 by have := S.small; omega)
  have cnt : B.card ≤ 3*m+114 := by
    rw [show B = Icc _ _ by rfl,Nat.card_Icc]
    omega
  have sub : W ⊆ insert none ((A ×ˢ B).image some) := by
    intro c b
    obtain ⟨l,T,⟨g,_,rfl⟩,e₀,x,y⟩ := r c b
    unfold tag Subsets.tag
    split
    next n =>
      have u := f g e₀ x y
      have low := small _ u
      have hi := meeting h p s (mem_filter.mp mj).2 (mem_filter.mp u).2
      have d := c₀.first _ l.property T g n
      have q := c₀.last _ l.property T g n
      have m₀ : z₀ l.val T ∈ B := mem_Icc.mpr (by omega)
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,m₀⟩))
    next => exact mem_insert_self _ _
  refine (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans ?_) _))
  rw [card_product]
  exact Nat.mul_le_mul cap cnt

end
end Voronoi.Powers
