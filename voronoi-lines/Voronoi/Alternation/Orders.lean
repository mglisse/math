import Voronoi.Alternation.Panels

/-!
# The order theorem after an arbitrary fixed number of logarithms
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

def mistakes (how : WalkTest.Method) (k r : ℕ) := 5*(9*WalkTest.size how r+1)^4*k

def layers (how : WalkTest.Method) (k r : ℕ) := 36 * (36 * (demand how (mistakes how k r) r + 1))

def total (how : WalkTest.Method) (b r h : ℕ) := expand b (expand b (expense how b r h))

def cost (how : WalkTest.Method) (b r h : ℕ) := 2 * total how b r h

theorem sufficient (b : layers how k r ≤ N) (u : N ≤ 36*i) (v : i ≤ 36*j) :
    demand how (mistakes how k r) r < j := by
  unfold layers at b
  omega

variable [Fintype ι]

theorem all_orders (g : Good D v w E k) (s : SimplePair v w E)
    (big : layers how k r ≤ Fintype.card ι) :
    Thin v w E (total how (Fintype.card ι) r h) := by
  refine gather D v w E univ ?_
  intro F sub U _ c A fit
  rw [card_univ] at c
  apply Thin.flip
  refine gather D w v F U ?_
  intro S sl W wl a B best
  apply Thin.flip
  have drawn : Drawn (measure D A B) v w S W (WalkTest.size how r) (mistakes how k r) := by
    refine draw g (sl.trans sub) ?_ ?_
    · exact fun _ m => (fit _ (sl m)).restrict wl
    · intro e me
      obtain ⟨p,t⟩ := best _ me
      exact ⟨fun _ m => ⟨sub (p _ m).1,(p _ m).2⟩,t⟩
  exact drawn.count (restricted s (sl.trans sub)) (sufficient big c a)

theorem orient (g : Good D v w E k) (s : SimplePair v w E)
    (big : layers how k r ≤ Fintype.card ι) :
    Charged E v w (cost how (Fintype.card ι) r h) :=
  peel fun _ sub => all_orders (fun _ t => g _ (t.trans sub)) (restricted s sub) big

end
end Voronoi.Alternation
