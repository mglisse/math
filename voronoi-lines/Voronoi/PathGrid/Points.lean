import Voronoi.PathGrid.Data

/-!
# Only the bottom nodes and the selected witnesses count towards the height
-/

namespace Voronoi.PathGrid

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches
open scoped Classical
noncomputable section

variable {E α ι κ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] [LinearOrder α] [Fintype ι]
variable {p q : ι → Node f} {g : ι → Finset α} {w : Node f → ℕ}
variable {H : α × α → Node f → Node f → Prop} {z : ι → Finset α → β}
variable {C D G K L M n m h k b t : ℕ} {R : ℝ}

theorem points [Nonempty ι] (s : Across g p q H)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h) :
    ∃ (T : Finset (Node f)), T.Nonempty ∧ T.card ≤ 2^rank h ∧ (∀ i, q i ∈ T) ∧
      ∀ e i, e ∈ two (g i) → ∃ a : ↥T, p i ≤ a.val ∧ a.val ≤ q i ∧ H e (p i) a.val := by
  let i₀ : ι := Classical.arbitrary ι
  letI : Nonempty (Node f) := ⟨q i₀⟩
  choose! r a b using s
  let d : (α × α) × ι → Node f := fun y => r y.2 y.1
  let T := univ.image q ∪ univ.image d
  have v (i) : q i ∈ T := mem_union_left _ (mem_image_of_mem q (mem_univ i))
  refine ⟨T,⟨_,v i₀⟩,?_,v,?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans (card_univ.le))
      (card_image_le.trans card_univ.le)).trans (number size card))
  intro e i u
  exact ⟨⟨_,mem_union_right _ (mem_image_of_mem d (mem_univ (e,i)))⟩,a i e u,b i e u⟩

variable [LinearOrder ι] {l : ι → ι} {B : α × α → Finset ι}

omit [Fintype ι] [Fintype α] in
theorem exclusive (o : Traversal w) (t : Times p q w l) (y : Spans.Visits g l B)
    {e i j c} (a : i ∈ B e) (b : j ∈ B e) (r : p i ≤ c) (s : c ≤ q i)
    (v : p j ≤ c) (d : c ≤ q j) : i = j := by
  rcases lt_trichotomy i j with x|x|x
  · exact False.elim ((t.before (y.apart e a b x)).not_ge (o.mono (v.trans s)))
  · exact x
  exact False.elim ((t.before (y.apart e b a x)).not_ge (o.mono (r.trans d)))

omit [Fintype ι] [Fintype α] in
theorem located [Nonempty ι] {u : κ → Node f} {A : α × α → Finset κ}
    (o : Traversal w) (t : Times p q w l) (y : Spans.Visits g l B)
    (r : α × α → ι → κ) (data : ∀ e i, i ∈ B e →
      p i ≤ u (r e i) ∧ u (r e i) ≤ q i ∧ H e (p i) (u (r e i)))
    (used : ∀ e, ∀ z ∈ A e, ∃ i ∈ B e, r e i = z) :
    ∃ a, Located u A a H := by
  choose! i m eq using used
  have cmp (e z) (v : z ∈ A e) : p (i e z) ≤ u z ∧ u z ≤ q (i e z) ∧
      H e (p (i e z)) (u z) := by
    have d := data e (i e z) (m e z v)
    rwa [eq e z v] at d
  refine ⟨fun e z => p (i e z),fun _ _ h => (cmp _ _ h).2.2,fun _ _ h => (cmp _ _ h).1,?_⟩
  intro e a v b s c k x q₀ f
  have same := exclusive o t y (m e a v) (m e b s) k (x.trans (cmp _ _ v).2.1) q₀
    (f.trans (cmp _ _ s).2.1)
  exact (eq e a v).symm.trans ((congrArg (r e) same).trans (eq e b s))

end
end Voronoi.PathGrid
