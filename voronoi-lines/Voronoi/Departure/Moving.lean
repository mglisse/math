import Voronoi.Departure.Higher
import Voronoi.Postorder.Density

/-!
# Ordering the moving endpoints at a central step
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

def density (m : ℕ) := Postorder.density (Spatial.packing R3 8).choose m

theorem Moving.gaps (h : Moving B G U q) (g : B.Valid) (many : levels q ≤ n) :
    ∃ r : ι → ℕ, Postorder.Gaps G B.Z r := by
  let X (i : ι) : ℝ ×ₗ ℕ := toLex (B.order (middle many) i,B.route.rank i)
  let A := B.V.image X
  refine ⟨fun i => Ordered.rank A (X i),fun _ _ f => (h.up f).pos,
    fun _ _ _ a b ne le => h.gap (enough many) b a ne.symm le,?_⟩
  intro c d b i j a cd cb ij ia ne rank
  have key : X c ≤ X i :=
    le_of_not_gt fun e => rank.not_gt ((Ordered.rank_order
      (mem_image_of_mem X (h.up ia).first) (mem_image_of_mem X (h.up cb).first)).mpr e)
  apply h.stop g many cd cb ij ia ne
  · rcases Prod.Lex.toLex_le_toLex.mp key with lt|⟨eq,_⟩
    · exact lt.le
    exact eq.le
  intro same
  rcases Prod.Lex.toLex_le_toLex.mp key with lt|⟨_,le⟩
  · exact (lt.ne (g.order_eq same _)).elim
  exact le

theorem Moving.count [LinearOrder ι] (h : Moving B G U q) (g : B.Valid) (many : levels q ≤ n)
    (size : B.V.card ≤ m) (sub : ∀ e ∈ E, G e.1 e.2) : E.card ≤ density m * B.V.card := by
  obtain ⟨_,w⟩ := h.gaps g many
  have ends : E ⊆ B.V ×ˢ B.V := fun _ e =>
    mem_product.mpr ⟨(h.up (sub _ e)).first,(h.up (sub _ e)).last⟩
  exact w.count (Spatial.packing R3 8).choose_spec size ends sub

theorem Steps.count [LinearOrder ι] (h : Steps B G B.height q) (g : B.Valid)
    (many : levels q ≤ n) (size : B.V.card ≤ m) (sub : ∀ e ∈ E, G e.1 e.2) :
    E.card ≤ density m * B.V.card := by
  have z : Moving B G B.height q := ⟨h,fun _ _ _ => h.motion g (enough many)⟩
  exact z.count g many size sub

end
end Voronoi.Departure
