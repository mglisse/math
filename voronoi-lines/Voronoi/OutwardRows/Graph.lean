import Voronoi.OutwardRows.Small
import Voronoi.OpposedRows.Projection

/-!
# Constant density from local growth of the two stations and height
-/

namespace Voronoi.OutwardRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OpposedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

/-- A convenient form of the six-edge reduction. It suffices to
supply an order on the physical pairs on a connected small test. -/
theorem six (p : Seen T V E L)
    (test : ∀ F ⊆ E, Small V F → ∀ {r s}, r ≠ s → Colors T F r s → SixEdges.Ends (Pairs T F)) :
    ThinAt V E (OpposedRows.fee L) := by
  refine GraphCopies.classes p.copies ?_
  intro F sub sm
  refine (p.sub sub).roles ?_
  intro H h r s ne colors
  apply SmallStars.continuing
  apply SmallStars.few
  intro W w l
  have t := (w.trans h).trans sub
  have si : Simple V T.l W := fun a _ m _ b => sm a _ (h (w m)) _ (h (w b))
  exact SmallStars.projected (p.copies.sub t) si (test W t l ne (fun _ m => colors _ (w m)))
    (fun _ m => mem_image_of_mem T.l m)

theorem sparse (test : RisingRows.Test d 0 b) (p : Seen T V E L) (u : Local T V E f)
    (many : StationWalks.span (b+1) 4 ≤ n) : ThinAt V E (OpposedRows.fee L) := by
  obtain ⟨t,c⟩ := u.pick many
  refine six (p.pick t) ?_
  intro F h v r s ne colors
  exact ends test ((p.pick t).sub h) (c.sub h) v ne colors

theorem graph (d : ℕ) :
    ∃ b, 0 < b ∧ ∀ {S : Sample R3 (some d)} {Z β : Type} {L n : ℕ}
      {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z} {f : Frame R3},
      Seen T V E L → Local T V E f → b ≤ n → ThinAt V E (OpposedRows.fee L) := by
  obtain ⟨b,_,test⟩ := RisingRows.test d 0
  refine ⟨StationWalks.span (b+1) 4,Nat.succ_pos _,?_⟩
  intro S Z β L n T V E f p u
  exact sparse test p u

end
end Voronoi.OutwardRows
