import Voronoi.CenterSlice.Order

/-!
# Labels occur in blocks on both sides at a fixed height of the centers
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

variable {V : Finset ι} {x : ι → α} {y : ι → β} {Z : ι → E}

theorem split (s : a ≤ b) (t : ∀ e ∈ V, ∃ p, Trace A B (x e) f (Z e) a b H p) :
    ∀ i k, i ≠ k → Height.Split V (fun e => inner ℝ (Z e) f.T) x i k := by
  intro i k n
  refine Height.split_of_signed
    (m:=inner ℝ (locate (A k) f.e b) f.T-inner ℝ (locate (A i) f.e b) f.T) ?_
  intro e m l w r o
  obtain ⟨_,u⟩ := t e m
  obtain ⟨_,v⟩ := t w r
  subst i k
  exact u.order v n s

structure Full (A : α → Site E) (B : β → Site E) (i : α) (j : β) (f : Frame E)
    (X : E) (a b c H : ℝ) : Prop where
  win : Win A B i j X
  height : inner ℝ X f.N = H
  left : a < inner ℝ ((A i).foot X) f.e
  right : inner ℝ ((B j).foot X) f.e < a
  first : Track A B i f X b H
  last : Track B A j (turn f) X c H

theorem blocks (d : a ≤ b) (g : -a ≤ c)
    (s : ∀ e ∈ V, Full A B (x e) (y e) f (Z e) a b c H) :
    Comparisons.Consecutive V (fun e => inner ℝ (Z e) f.T) x ∧
    ∀ i j, i ≠ j → Height.Split V (fun e => inner ℝ (Z e) f.T) y i j := by
  constructor
  · apply Height.consecutive
    apply split (B:=B) (H:=H) d
    intro e m
    have q := s e m
    exact ⟨_,trace q.win q.height q.right q.left q.first⟩
  apply split (B:=A) (f:=turn f) (H:=H) (Z:=Z) g
  intro e m
  have q := s e m
  have l : inner ℝ ((A (x e)).foot (Z e)) (turn f).e < -a := by
    change inner ℝ _ (-f.e) < _
    rw [inner_neg_right]
    exact neg_lt_neg q.left
  have r : -a < inner ℝ ((B (y e)).foot (Z e)) (turn f).e := by
    change _ < inner ℝ _ (-f.e)
    rw [inner_neg_right]
    exact neg_lt_neg q.right
  exact ⟨_,trace (flip q.win) q.height l r q.last⟩

end
end Voronoi.CenterSlice
