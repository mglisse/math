import Voronoi.OffsetTests.Expand

/-!
# Obtaining the permanent colors on a positive fraction
-/

namespace Voronoi.OffsetTests

open Finset OffsetOrder OffsetWalks OffsetRules RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

theorem ready (q : Tested D.p E h) (s : S ⊆ E) (p : Prepared D S E) :
    OffsetWalks.Local D S h := by
  intro e m T u l
  obtain ⟨W,a,c,b⟩ := expand s p u l
  exact OffsetRules.enough b (q _ (s m) W a c)

theorem thin (q : Tested P E h) :
    ∃ (D : Ranges β) (S : Finset (β × β)), D.p = P ∧ S ⊆ E ∧
      E.card ≤ 4*(E.image Prod.fst).card + 2*S.card ∧ OffsetWalks.Local D S h := by
  obtain ⟨l,r,S,s,b,p⟩ := RowMarks.select q.independent
  exact ⟨⟨P,l,r⟩,S,rfl,s,b,ready q s p⟩

end
end Voronoi.OffsetTests
