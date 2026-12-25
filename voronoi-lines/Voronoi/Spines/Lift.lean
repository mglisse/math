import Voronoi.Spines.Segment

/-!
# Lifting a contact on one path into the original span
-/

namespace Voronoi.Spines

open Finset Orchard Panels Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B S T : Finset ℕ}
variable {F G : Rule} {f g : ℕ → ℕ} {x : Point M}
open Repetition (row bits)

theorem carry (z : Rising m f) (s : i < m) (t : j+2 < m)
    (u : k ≤ Agreement.next f j) (p : Seen S (f i) k) (q : Seen T (f i) k) :
    Agreed m f S T := by
  let d := m-1
  have top : d < m := by unfold d; omega
  have diff : f 0/2^k ≠ f d/2^k := by
    intro e
    apply (divides (z j (j+2) (by omega) t)).ne u
    exact le_antisymm (Nat.div_le_div_right (z _ _ (by omega) t).le)
      ((Nat.div_le_div_right (compare z (by unfold d; omega : j+2 ≤ d) top)).trans
        (e.ge.trans (Nat.div_le_div_right (compare z (Nat.zero_le j) (by omega)))))
  obtain ⟨c,m,h,l⟩ := separate diff (compare z (Nat.zero_le i) s)
    (compare z (by unfold d; omega : i ≤ d) top)
  exact ⟨c,p m,q m,0,by omega,d,top,h.le,l⟩

def Resolve (F G : Rule) (M n : ℕ) :=
  ∀ (A B : Finset ℕ) (x : Point M) (i j : ℕ), Occupied A x i → Occupied B x i →
    j ≤ bits M → Rows (along A (F A) x) (along B (G B) x) i j n →
      Contact (along A (F A) x) (along B (G B) x) i j

def Mark (F : Rule) (M : ℕ) :=
  ∀ (A : Finset ℕ) (x : Point M) i, i ≤ bits M → Forked A x i → Seen (F A) x.val i

def Own (F : Rule) (M : ℕ) := ∀ A i, i ∈ A → i ≤ M → i ∈ F A

theorem mark_make (y : Own F (bits M)) : Mark (make r M F) M :=
  fun _ _ _ l f => f.occupied.seen le_rfl (mem_union_left _ (y _ _ f.record l))

theorem mark_expensive (M r : ℕ) : Mark (Agreement.cuts (r+1) M) M :=
  fun _ _ _ l f => expensive f.occupied le_rfl (Agreement.own f.index_mem l r)

end
end Voronoi.Spines
