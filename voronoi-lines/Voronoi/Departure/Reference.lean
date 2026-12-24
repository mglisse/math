import Voronoi.Departure.Path
import Voronoi.Departure.Sides

/-!
# Paying once for a fixed choice of the reference steps
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

/-- A reference a at b reaches the length of cb, and precedes c,
throughout this list. -/
def Fixed (B : Book ι n) (c b : ι) :=
  B.Up c b ∧ ∃ a, B.Up a b ∧ a ≠ c ∧
    ∀ u, B.order u a ≤ B.order u c ∧ B.len c b ≤ B.width u a b

def rowSize := levels testSize

def Reference (B : Book ι n) (c b : ι) :=
  B.Up c b ∧ ∃ a, B.Up a b ∧ a ≠ c ∧
    Often rowSize (fun u => B.order u a ≤ B.order u c ∧ B.len c b ≤ B.width u a b)

theorem Book.Valid.fixed (g : B.Valid) : Steps B (Fixed B) B.height testSize := by
  refine ⟨fun _ _ h => h.1,fun _ _ h => g.height h.1.first h.1.last,?_⟩
  rintro c b d ⟨cb,a,ab,na,ref⟩ ⟨cd,_⟩ nb
  apply unless_often
  rintro ⟨e,w⟩
  apply (g.sub e).path le_rfl (ab.sub e) (cb.sub e) (cd.sub e) na nb (fun _ => ref _)
  intro k
  obtain ⟨u,v⟩ := Classical.not_imp.mp (w k)
  exact ⟨u,le_of_not_ge v⟩

theorem Book.Valid.refs [LinearOrder ι] (g : B.Valid) (size : B.V.card ≤ m) :
    Counts (Reference B) (lists n rowSize * (density m * B.V.card)) := by
  have bound (e : Fin rowSize ↪o Fin n) : Counts (Fixed (B.sub e)) (density m * B.V.card) :=
    fun _ sub => (g.sub e).fixed.count (g.sub e) le_rfl size sub
  refine (Counts.family bound).sub ?_
  rintro c b ⟨cb,a,ab,h,e,v⟩
  exact ⟨e,cb.sub e,a,ab.sub e,h,v⟩

def Rest (B : Book ι n) (c b : ι) :=
  B.Up c b ∧ ¬Reference B c b ∧ ¬Reference B.turn b c

theorem steps_left (B : Book ι n) : Steps B (Rest B) B.len rowSize := by
  refine ⟨fun _ _ h => h.1,fun _ _ _ => le_rfl,?_⟩
  intro c b d cb cd ne
  apply unless_often
  intro h
  apply cb.2.2
  refine ⟨cb.1.turn,d,cd.1.turn,ne.symm,h.mp ?_⟩
  intro k p
  obtain ⟨a,b'⟩ := Classical.not_imp.mp p
  rw [order_turn,order_turn]
  refine ⟨neg_le_neg a,?_⟩
  change B.len b c ≤ B.width k c d
  rw [B.len_flip c b]
  exact le_of_not_ge b'

theorem steps_right (B : Book ι n) :
    Steps B.turn (fun i j => Rest B j i) B.turn.len rowSize := by
  refine ⟨fun _ _ h => h.1.turn,fun _ _ _ => le_rfl,?_⟩
  intro b c a cb ab ne
  apply unless_often
  intro h
  apply cb.2.1
  refine ⟨cb.1,a,ab.1,ne.symm,h.mp ?_⟩
  intro k p
  obtain ⟨x,y⟩ := Classical.not_imp.mp p
  rw [order_turn,order_turn] at x
  refine ⟨neg_le_neg_iff.mp x,?_⟩
  change ¬ B.width k a b ≤ B.len b c at y
  rw [B.len_flip c b] at y
  exact le_of_not_ge y

end
end Voronoi.Departure
