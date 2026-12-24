import Voronoi.Departure.Width

/-!
# An upper bound on the width forces a gap in anchor distances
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

/-- The order on the partners b,d of c controls the available
width on cd. In one application U is the length of cb, in the
other the distance from the anchor on c to the line b. -/
structure Steps (B : Book ι n) (G : ι → ι → Prop) (U : ι → ι → ℝ) (q : ℕ) : Prop where
  up : ∀ ⦃i j⦄, G i j → B.Up i j
  limit : ∀ ⦃i j⦄, G i j → U i j ≤ B.len i j
  cut : ∀ ⦃c b d⦄, G c b → G c d → b ≠ d →
    Usually q (fun k => B.order k b ≤ B.order k d → B.width k c d ≤ U c b)

namespace Steps
variable (h : Steps B G U q)
include h

theorem sub (e : Fin m ↪o Fin n) (s : ∀ ⦃i j⦄, F i j → G i j) :
    Steps (B.sub e) F U q :=
  ⟨fun _ _ g => (h.up (s g)).sub e,fun _ _ g => h.limit (s g),
    fun _ _ _ a b ne => (h.cut (s a) (s b) ne).sub e.injective⟩

theorem prior (cb : G c b) (cd : G c d) (ne : b ≠ d) (l : B.len c d ≤ B.len c b) :
    Usually (q+q) (fun k => B.order k b ≤ B.order k d ∧ B.width k c d ≤ U c b) := by
  apply ((h.cut cb cd ne).and (h.cut cd cb ne.symm)).imp
  rintro k ⟨x,y⟩
  have p : B.order k b ≤ B.order k d := by
    by_contra! e
    have z := (h.up cb).visit k
    linarith only [z.size,z.pos,y e.le,h.limit cd,l]
  exact ⟨p,x p⟩

theorem jump (many : q+q < n) (cb : G c b) (cd : G c d) (ne : b ≠ d)
    (l : B.len c d ≤ B.len c b) : 100000000000000000*B.len c d < U c b := by
  obtain ⟨k,_,s⟩ := some_step (h.prior cb cd ne l) many
  have z := (h.up cd).visit k
  linarith only [z.size,z.pos,s]

theorem gap (many : q+q < n) (cb : G c b) (cd : G c d) (ne : b ≠ d)
    (l : B.len c d ≤ B.len c b) : 512*B.len c d < B.len c b := by
  linarith only [h.jump many cb cd ne l,h.limit cb,(h.up cd).pos]

theorem pos (many : q+q < n) (cb : G c b) (cd : G c d)
    (l : B.len c d < B.len c b) : 0 < U c b := by
  have ne : b ≠ d := by rintro rfl; exact l.false
  linarith only [h.jump many cb cd ne l.le,(h.up cd).pos]

end Steps

end
end Voronoi.Departure
