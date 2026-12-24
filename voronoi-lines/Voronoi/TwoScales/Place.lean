import Voronoi.TwoScales.Radius

/-!
# Counting with a separate spatial scale on every pair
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

/-- The order on the nodes only enters through separation of complete
paths. We may choose a different node for each pair of a mark. -/
def Placed (S : Sample R3 χ) (C : ℝ) (F : S.label → S.label → Prop) :=
  ∃ (X₀ : Finset R3) (f : SpatialTree.Levels X₀) (p q : ↥S.M → Node f),
    (∀ i, p i ≤ q i) ∧ Comparable S p q ∧
    Along S F (ShortPairs.length S) C p q ∧
    Along S (fun x y => ¬ F x y) (fun i _ _ => S.d i) C p q

def turns (V : Motion χ) (m D : ℕ) := Anchors.amount 0 D (words V m+1)+1

def priceAt (V : Motion χ) (m : ℕ) (g : ℕ → ℕ) (h : ℕ) := cost V m g h + cost V m g h

theorem placed (V : Motion χ) {g : ℕ → ℕ} (pc : 1 ≤ C) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio C R+2) n₀)
    (tree : Spatial.Packing (R3 × ℝ) 32 k₀)
    (loc : Placed S C F) (inside : Hulls.Projects S (tagAt S) l₀)
    [LinearOrder β] {marks : Finset S.label → Finset β} (h : Names S.M π₀ name marks)
    (first : Test S π₀ name F (ShortPairs.length S) R m (g (levels S.n)))
    (last : Test S π₀ name (fun x y => ¬F x y) (fun i _ _ => S.d i) R m (g (levels S.n))) :
    S.M.card ≤ (support S.M).card * Branches.toll (turns V m n₀) (levels S.n)
      (priceAt V m g (levels S.n)) (k₀*2) (113*l₀) := by
  obtain ⟨X₀,f,p,q,low,r,u,v⟩ := loc
  obtain ⟨w,z,walk⟩ := Node.walks f
  have sm : Fintype.card ↥S.M ≤ 2^(levels S.n) := by
    rw [Fintype.card_coe]
    exact S.size.trans (levels_large _).le
  have eq : (univ : Finset ↥S.M).image (fun i => marks i.val) = S.M.image marks := by
    ext x
    constructor
    · intro w
      obtain ⟨j,_,rfl⟩ := mem_image.mp w
      exact mem_image_of_mem marks j.property
    intro w
    obtain ⟨j,l,rfl⟩ := mem_image.mp w
    exact mem_image.mpr ⟨⟨j,l⟩,mem_univ _,rfl⟩
  have test {w : Node f → ℕ} (o : Branches.Traversal w) :
      Branches.Steps (fun i => marks i.val) p q w (turns V m n₀) (priceAt V m g (levels S.n)) :=
    steps V o h pc pr pack (Nat.le_succ _) (Nat.succ_pos _) u v first last
  have b := Branches.by_color (Node.tree tree) walk low
    (fun i => (h.size _ i.property).trans (S.s.size _ i.property)) (by omega)
    (by have := S.small; omega) sm (test walk.left) (test walk.right)
    (projected h inside) (overlap h (radius_local r))
  rw [eq,card_image_of_injOn h.inj] at b
  exact b.trans (Nat.mul_le_mul_right _ h.supported)

theorem small_price (V : Motion χ) (m : ℕ) {g : ℕ → ℕ} (b : Slow g) :
    Repetition.Small (priceAt V m g) :=
  (Repetition.Small.costs (slow_cost V m b)).add (Repetition.Small.costs (slow_cost V m b))

end
end Voronoi.TwoScales
