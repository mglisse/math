import Voronoi.Chase.Tracks

/-!
# Retaining the last half or reversing the first half
-/

namespace Voronoi.Chase

open Finset Fast Compression
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}

theorem Along.suffix (v : Along V S P p (2*H) M k) :
    Along V S P (suffix H p) H M k :=
  ⟨v.localRules.suffix,fun _ _ _ _ d t i l => v.align d t (H+i) (by omega),
    fun _ _ _ _ _ d w t i l => v.bend d w t (H+i) (by omega)⟩

theorem Along.back (v : Along V S P p (2*H) M k) :
    Against V S P (back H M p) H M k := by
  refine ⟨v.localRules.back,?_,?_⟩
  · intro n a e f d t i l
    have x := v.align d t (H-i) (by omega)
    have y := v.localRules.cap d.right a (H-i) (by omega)
    unfold Compression.back
    omega
  · intro n a e f g d w t i l
    have x := v.bend d w t (H-(i+1)) (by omega)
    rw [show H-(i+1)+1 = H-i by omega] at x
    have y := v.localRules.cap w.new (!a) (H-(i+1)) (by omega)
    unfold Compression.back
    omega

theorem Along.inner (v : Along V S P p h M k) (d : Face V S P n a e f)
    (t : n ≤ k) (l : i ≤ h) :
    ∃ x, Move V S P a x f ∧ p a i x ≤ p a i e := by
  obtain ⟨x,m,rfl|⟨y,j,r,z,u⟩⟩ := d.inner
  · exact ⟨_,m,le_rfl⟩
  exact ⟨x,m,(v.localRules.same z.left m.old a u i l).symm.le.trans
    (v.align z (by omega) i l).le⟩

end
end Voronoi.Chase
