import Voronoi.LocalMount.Radial

/-!
# Reducing the annulus test to ordered observations
-/

namespace Voronoi.LocalMount

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}

variable {R : Z → Annuli n (16*K)}

theorem Selected.ordered [Fintype Z] (w : Selected p A R) (k : 1 ≤ K)
    (copies : LocalGrid.CopiesAt A.f V L) (seq : LocalRings.Ordered V R) :
    Ordered p A V univ L K := by
  refine ⟨from_tags copies,fun e _ => w.core e,fun e _ i => w.step e i,
    fun e _ i a => (half_pos ((R e).lo_pos i)).trans_le (w.length k e i a).1,?_,?_⟩
  · intro a e _ z _ same i o
    have d := copies.tags a e z same
    have l := w.close e a
    rw [origin d] at l
    have t := (dist_triangle_right _ _ _).trans (add_le_add l (w.close z a))
    have l₀ := seq.start a e e rfl i
    have l₁ := seq.start a z e same.symm i
    linarith only [mul_le_mul_of_nonneg_left t (zero_le_one.trans k),
      l₀,l₁,(R e).lo_pos i,(w.length k e i o).1]
  intro a e _ z _ same i j lt m n
  linarith only [seq.gaps a e z same i j lt,(w.length k z j n).1,
    mul_le_mul_of_nonneg_left (w.length k e i m).2 (zero_le_one.trans k),(R z).lo_pos j]

theorem geometric (k : 1 ≤ K)
    (test : ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {A : Sheet S Z n},
      Fintype.card Z ≤ LocalRings.slots S.label (Time S) → Ordered p A V univ L K → ThinAt V univ J) :
    LocalRings.Geometric p.place (pairs S) L n J (16*K) := by
  intro Z β _ f V R n c a h
  obtain ⟨u₀,X,w⟩ := choices h
  have r := test n (w.ordered k c a)
  rwa [ThinAt,Log.Cut.Overlap.Thin,Log.Cut.Overlap.mass,card_univ] at r

end
end Voronoi.LocalMount
