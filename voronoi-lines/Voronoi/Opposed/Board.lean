import Voronoi.TravelSpeed.Neighbors
import Voronoi.LocalTravel.Reach
import Voronoi.Travel.Apart

/-!
# Opposite travel in ordered radius layers
-/

namespace Voronoi.Opposed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A B : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}

structure Board (S : Sample R3 χ) (T : ℝ) (U : R3) (σ : Bool → Bool)
    (F : S.label → S.label → Prop) (R : Ribbon.Rows S F n) : Prop where
  thin : Travel.Thin S T
  cap : Cap S U
  diff : σ false ≠ σ true
  rows : SetUp S σ F R (fun t e => S.d (R t e))
  close : ∀ ⦃i j⦄, i < j → ∀ e f, Pace S T (R i e) (R j f)
  jump : ∀ ⦃i j⦄, i < j → ∀ e f, 10000000000000000*S.r (R i e) ≤ S.r (R j f)

theorem Board.test (p : Board S T U σ F R) : Test S U := by
  refine ⟨by linarith only [p.cap.unit],?_⟩
  intro i m x h
  linarith only [p.cap.near i m x h]

theorem Board.swap (p : Board S T U σ F R) (a : Bool) : σ (!a) = !(σ a) := by
  have v := p.diff
  cases a <;> cases ht : σ true <;> cases hf : σ false <;>
    simp_all only [Bool.not_true,Bool.not_false]

theorem Board.sub (p : Board S T U σ F R) (t : Fin m ↪o Fin n) :
    Board S T U σ F (R ∘ t) where
  thin := p.thin
  cap := p.cap
  diff := p.diff
  rows := ⟨p.rows.same,fun _ => p.rows.hit _,fun _ => p.rows.pos _,fun _ => p.rows.range _,
    fun _ _ z => p.rows.gap (t.strictMono z)⟩
  close := fun _ _ z => p.close (t.strictMono z)
  jump := fun _ _ z => p.jump (t.strictMono z)

end
end Voronoi.Opposed
