import Voronoi.StarTriples.Cells
import Voronoi.ShiftAngles.Exclusion

/-!
# Projecting a bounded test to its original labels
-/

namespace Voronoi.StarTriples

open Finset Endpoint Log Log.Cut Log.Cut.Overlap Compression
open scoped Classical
noncomputable section

variable {Z α β ι : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b : ℕ} {a : Bool} {e x y z : Z} {j : β}
variable {P Q : ι → Z → Z → Prop} {U W : Finset ι}

def form (l : Z → α × α) (H : Finset Z) (i j : α) := ∃ w ∈ H, l w = (i,j)

open Exponent Exponent.Count Exponent.Nearest AngularScale Ribbon
variable {d q : ℕ} {S : Sample R3 (some d)} {r s : Fin (S.k+2)} {l : Z → S.label × S.label}

def back (l : Z → S.label × S.label) (H : Finset Z) (v : Edges S (form l H)) : Z :=
  v.property.choose

theorem mark (v : Edges S (form l H)) : back l H v ∈ H := v.property.choose_spec.1
theorem pair (v : Edges S (form l H)) : l (back l H v) = v.val := v.property.choose_spec.2

theorem restore (g : Set.InjOn l (H : Set Z)) {w : Z} (m : w ∈ H) :
    ∃ v : Edges S (form l H), back l H v = w := by
  let v : Edges S (form l H) := ⟨l w,w,m,rfl⟩
  exact ⟨v,g (mark v) m (pair v)⟩

theorem roles (s' : H ⊆ E) (ne : r ≠ s)
    (colors : ∀ w ∈ E, S.color (l w).1 = r ∧ S.color (l w).2 = s) :
    RoleGraph S (form l H) r s := by
  refine ⟨ne,?_⟩
  rintro i j ⟨w,m,a⟩
  simpa only [a] using colors w (s' m)

theorem size (l : Z → S.label × S.label) (e x z : Z) (q : ℕ) :
    (LocalFrames.labels S (form l (tri e x z))).card ≤ 9*q+6 := by
  let H := tri e x z
  have sm : H.card ≤ 3 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)) 1)
    exact (card_singleton _).le
  have sub : LocalFrames.labels S (form l H) ⊆
      H.image (fun i => (l i).1) ∪ H.image (fun i => (l i).2) := by
    intro i a
    obtain ⟨j,⟨w,m,t⟩|⟨w,m,t⟩⟩ := LocalFrames.mem.mp a
    · exact mem_union_left _ (mem_image.mpr ⟨w,m,congrArg Prod.fst t⟩)
    exact mem_union_right _ (mem_image.mpr ⟨w,m,congrArg Prod.snd t⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (card_image_le.trans sm) (card_image_le.trans sm)).trans (by omega)))

end
end Voronoi.StarTriples
