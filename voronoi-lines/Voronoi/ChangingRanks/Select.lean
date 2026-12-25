import Voronoi.ChangingRanks.Fixed

/-!
# Counting all edge shapes
-/

namespace Voronoi.ChangingRanks

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts
open scoped Classical
noncomputable section

variable {α β γ δ ι : Type} {h m k r b : ℕ} {a : Bool}
variable {X : ι → Measure β h} {B : Measure β h} {D : Data α ι h}
variable {v w : α → β} {H : ι → ℝ} {e f : α} {i : ι} {S T E : Finset α}
variable {W U : Finset ι} {p : ι → δ → ℝ}

open Alternation (roles tint tip Drawn)

variable [Fintype γ] [Fintype ι]

theorem count (c : Ends X H γ m) (top : 2^h ≤ Towers.tower r)
    (u : Drawn X v w E W ((22*r+5)) k) (s : SimplePair v w E)
    (many : demand γ k r < W.card) : Thin v w E (expense γ (Fintype.card ι) k r m) := by
  refine Compression.group (V:=roles v w) (k:=k) (n:=required γ k r+k)
    (fun e i t => ∃ g, shape (X i) (v e) (w e) g t) ?_ many ?_
  · intro e m U sub l
    have cap : ({e} : Finset α).card ≤ (22*r+5) := by
      rw [card_singleton]; omega
    obtain ⟨i,n,T,z,f⟩ := u _ (singleton_subset_iff.mpr m) cap U sub l
    have a := f.left.inside e (by simp)
    have b := f.right.inside e (by simp)
    exact ⟨i,n,shapes (X i) (v e) (w e) (a.1.trans b.2) (b.1.trans a.2)⟩
  exact fun _ sub _ l big => at_shape c top (u.sub sub l) (restricted s sub) big

end
end Voronoi.ChangingRanks
