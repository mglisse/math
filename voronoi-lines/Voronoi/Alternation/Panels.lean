import Voronoi.Alternation.Draw

/-!
# Group by containment or crossing direction
-/

namespace Voronoi.Alternation

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {how : WalkTest.Method}
variable {α β ι : Type} {k r n b t h H M i j l m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {v w : α → β} {p : α → ℝ} {B : Measure β h}
variable {U W : Finset ι} {N : ℕ}

open Exponent Exponent.Count
variable {X : ι → Measure β h} {D : Data α ι h}

variable [Fintype ι]

def price (how : WalkTest.Method) (b r h : ℕ) := 1 + WalkTest.cost how b r (2^h)

def demand (how : WalkTest.Method) (k r : ℕ) := Fintype.card Shape * (WalkTest.layers how k r + k) + k

def expense (how : WalkTest.Method) (b r h : ℕ) := 2^b * Fintype.card Shape * price how b r h

theorem Drawn.fixed (u : Drawn X v w E W (WalkTest.size how r) k) (s : SimplePair v w E)
    (many : WalkTest.layers how k r + k < W.card) (type : Shape)
    (z : ∀ e ∈ E, ∀ i ∈ W, ∃ g, shape (X i) (v e) (w e) g type) :
    Thin v w E (price how (Fintype.card ι) r h) := by
  have t : k < W.card := by omega
  have a : WalkTest.layers how k r < W.card := by omega
  have l : 1 ≤ price how (Fintype.card ι) r h := Nat.le_add_right ..
  have b : WalkTest.cost how (Fintype.card ι) r (2^h) ≤ price how (Fintype.card ι) r h := Nat.le_add_left ..
  rcases type with (_|_)|⟨(_|_),(_|_)⟩
  · exact (u.within s (room how r) t (fun e m i n => (z e m i n).choose_spec)).mono l
  · exact ((u.swap.within s.flip (room how r) t (fun e m i n => (z e m i n).choose_spec)).mono l).flip
  · apply Thin.mono (u.crossing s a ?_) b
    exact fun e m i n => (z e m i n).choose_spec.1
  · apply Thin.mono (u.reflect.crossing s a ?_) b
    exact fun e m i n => (z e m i n).choose_spec.1
  · apply Thin.flip
    apply Thin.mono (u.swap.crossing s.flip a ?_) b
    exact fun e m i n => (z e m i n).choose_spec.1
  · apply Thin.flip
    apply Thin.mono (u.swap.reflect.crossing s.flip a ?_) b
    exact fun e m i n => (z e m i n).choose_spec.1

theorem Drawn.count (u : Drawn X v w E W (WalkTest.size how r) k) (s : SimplePair v w E)
    (many : demand how k r < W.card) : Thin v w E (expense how (Fintype.card ι) r h) := by
  refine Compression.group (V:=roles v w) (k:=k) (n:=WalkTest.layers how k r+k)
    (fun e i t => ∃ g, shape (X i) (v e) (w e) g t) ?_ many ?_
  · intro e m U sub l
    have cap : ({e} : Finset α).card ≤ WalkTest.size how r := by
      rw [card_singleton]; exact le_trans (by decide : 1 ≤ 2) (room how _)
    obtain ⟨i,n,T,z,f⟩ := u _ (singleton_subset_iff.mpr m) cap U sub l
    have a := f.left.inside e (by simp)
    have b := f.right.inside e (by simp)
    exact ⟨i,n,shapes (X i) (v e) (w e) (a.1.trans b.2) (b.1.trans a.2)⟩
  exact fun _ sub _ l big => (u.sub sub l).fixed (restricted s sub) big

end
end Voronoi.Alternation
