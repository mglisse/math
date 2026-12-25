import Voronoi.ChangingRanks.Views

/-!
# Cancelling the common endpoint when comparing overlap lengths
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

theorem equal (a : Bool) (x : roles v w a e = roles v w a f) (B : Measure β h) :
    tip B v w a e = tip B v w a f := by
  cases a
  · exact congrArg (fun y => (B.L y).r) x
  exact congrArg (fun y => -(B.R y).l) x

theorem same (l : tip B v w false e = tip B v w false f)
    (r : tip B v w true e = tip B v w true f) : tint B v w e = tint B v w f := by
  have x : (B.L (v e)).r = (B.L (v f)).r := l
  have y : (B.R (w e)).l = (B.R (w f)).l := neg_injective r
  unfold tint Measure.gap
  rw [x,y]

theorem longer (p : Cross B (v e) (w e)) (q : Cross B (v f) (w f))
    (d : roles v w a e = roles v w a f) :
    tint B v w e < tint B v w f ↔ tip B v w (!a) e < tip B v w (!a) f := by
  have x : tip B v w (!(!a)) e = tip B v w (!(!a)) f := by
    rw [Bool.not_not]
    exact equal _ d B
  refine ⟨?_,fun l => Alternation.longer p l x.le⟩
  intro l
  rcases lt_trichotomy (tip B v w (!a) e) (tip B v w (!a) f) with r|r|r
  · exact r
  · have g := equal _ d B
    cases a
    · exact (l.ne (same g r)).elim
    exact (l.ne (same r g)).elim
  exact (l.not_gt (Alternation.longer q r x.ge)).elim

theorem no_larger (p : Cross B (v e) (w e)) (q : Cross B (v f) (w f))
    (d : roles v w a e = roles v w a f) :
    tint B v w e ≤ tint B v w f ↔ tip B v w (!a) e ≤ tip B v w (!a) f :=
  by simpa only [not_lt] using (longer q p d.symm).not

end
end Voronoi.ChangingRanks
