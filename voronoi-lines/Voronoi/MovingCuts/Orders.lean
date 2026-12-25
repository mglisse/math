import Voronoi.MovingCuts.Costs

/-!
# The order estimate with finitely many alternatives for each cut
-/

namespace Voronoi.MovingCuts

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts ChangingRanks
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {h m k r b i j N n : ℕ} {D : Data α ι h}
variable {v w : α → β} {H : ι → ℝ} {e f : α} {S T E : Finset α}
open Alternation (Drawn draw)

variable [Fintype ι] [Fintype γ]

theorem all_orders (c : Menu D.p H γ m) (cap : 2^h ≤ Towers.tower r)
    (g : Good D v w E k) (s : SimplePair v w E)
    (big : layers γ k r ≤ Fintype.card ι) :
    Thin v w E (total γ (Fintype.card ι) k r m) := by
  refine gather D v w E univ ?_
  intro F sub U _ u A fit
  rw [card_univ] at u
  apply Thin.flip
  refine gather D w v F U ?_
  intro S sl W wl a B best
  apply Thin.flip
  have drawn : Drawn (measure D A B) v w S W (22*r+5) (mistakes k r) := by
    refine draw g (sl.trans sub) ?_ ?_
    · exact fun _ m => (fit _ (sl m)).restrict wl
    · intro e me
      obtain ⟨p,t⟩ := best _ me
      exact ⟨fun _ m => ⟨sub (p _ m).1,(p _ m).2⟩,t⟩
  exact ChangingRanks.count (ends c A B) cap drawn (restricted s (sl.trans sub)) (sufficient big u a)

theorem orient (c : Menu D.p H γ m) (cap : 2^h ≤ Towers.tower r)
    (g : Good D v w E k) (s : SimplePair v w E)
    (big : layers γ k r ≤ Fintype.card ι) :
    Charged E v w (cost γ (Fintype.card ι) k r m) :=
  peel fun _ sub => all_orders c cap (fun _ t => g _ (t.trans sub)) (restricted s sub) big

end
end Voronoi.MovingCuts
