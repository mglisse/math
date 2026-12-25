import Voronoi.LocalLists.Uniform

/-!
# Short walks in a star and its extensions
-/

namespace Voronoi.SmallStars

open Finset GraphCopies LocalLists Endpoint Compression
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}

def Meet (V : Bool → Z → β) (F : Finset Z) (a : Bool) :=
  ∀ x ∈ F, ∀ y ∈ F, V a x = V a y

def More (V : Bool → Z → β) (E : Finset Z) (a : Bool) (P : Z → Z → Prop) (e : Z) :=
  ∃ x ∈ E, V a e = V a x ∧ P e x

/-- At most two spokes continue from their other endpoints. The
condition R can restrict the ratios of the three spokes. -/
def Few (V : Bool → Z → β) (E : Finset Z) (a : Bool) (R P : Z → Z → Prop) :=
  ∀ U ⊆ E, Meet V U a → (∀ e ∈ U, ∀ x ∈ U, R e x) →
    (∀ e ∈ U, More V E (!a) P e) → U.card ≤ 2

theorem Meet.sub (p : Meet V E a) (s : H ⊆ E) : Meet V H a :=
  fun _ m _ h => p _ (s m) _ (s h)

theorem More.mono (p : More V F a P e) (s : F ⊆ E) : More V E a P e := by
  obtain ⟨x,h,l⟩ := p
  exact ⟨x,s h,l⟩

theorem star (m : Meet V U a) (ne : U.Nonempty) (sm : U.card ≤ 3) (f : Z → Z)
    (ends : ∀ x ∈ U, V (!a) x = V (!a) (f x)) :
    Small V (U ∪ U.image f) := by
  let B := U ∪ U.image f
  obtain ⟨e,h⟩ := ne
  have b : U ⊆ B := subset_union_left
  have path (x) (i : x ∈ B) : Walk V B e 2 x := by
    rcases mem_union.mp i with l|l
    · exact (Walk.next (.start (b h)) (m _ h _ l) i).long (by decide)
    obtain ⟨x,g,rfl⟩ := mem_image.mp l
    exact .next (.next (.start (b h)) (m _ h _ g) (b g)) (ends _ g) i
  exact ⟨⟨_,b h⟩,(card_union_le ..).trans ((Nat.add_le_add_right sm _).trans
    (Nat.add_le_add_left (card_image_le.trans sm) _)),
    fun x i y j => (path x i).flip.join (path y j)⟩

end
end Voronoi.SmallStars
