import Voronoi.ListCopies.Coordinates

/-!
# Validity of the common annuli in the copied graph
-/

namespace Voronoi.ListCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}

theorem six_copies {α ι : Type} [LinearOrder ι]
    {H : Finset (Tag α ι × Tag α ι)} (m : H.card ≤ 6) : Copies H 6 :=
  fun _ _ _ => (card_filter_le _ _).trans m

theorem Model.valid (w : Model T V F P f) (q : Valid T V F L K)
    (m : Small V F) (z : Fits T V F η P.A) : P.Valid (F.image f) 6 := by
  refine ⟨q.band,six_copies (card_image_le.trans m.size),?_,?_,?_,?_⟩
  · intro j l
    obtain ⟨e,h,rfl⟩ := mem_image.mp l
    change S.Hit (P.base (f e)) (site (f e) false) (site (f e) true)
    rw [w.label,w.label,w.base _ h]
    exact q.core _ h
  · intro j l i
    obtain ⟨e,h,rfl⟩ := mem_image.mp l
    change S.Hit (P.next (f e) i) (site (f e) false) (site (f e) true)
    rw [w.label,w.label,w.step _ h]
    exact q.outer _ h i
  · intro a j l k r s
    obtain ⟨e,h,rfl⟩ := mem_image.mp l
    obtain ⟨y,g,rfl⟩ := mem_image.mp r
    rw [w.label,w.label,w.base _ h,w.base _ g]
    exact z.close a _ h _ g ((w.same _ _ h _ g).mp s)
  intro j l i a
  obtain ⟨e,h,rfl⟩ := mem_image.mp l
  rw [w.move h]
  exact z.range _ h i a

end
end Voronoi.ListCopies
