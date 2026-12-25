import Voronoi.CoreTable.Annuli

/-!
# Every graph in the local annulus test supplies an ordered table
-/

namespace Voronoi.CoreTable

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}

variable {R : Z → Annuli n (16*K)} {f : Z → Edge S}
variable {u₀ : Z → Time S} {X : Fin n → Z → Time S}

variable [Fintype Z]

theorem Chosen.valid (w : Chosen R f u₀ X) (s : ContactOrder.band S) (p : 1 ≤ K)
    (copies : LocalGrid.CopiesAt f V L) (seq : LocalRings.Ordered V R) :
    Valid (witness f u₀ X) V univ L K := by
  refine ⟨s,from_tags copies,p,fun e _ => visited (w.core e),fun e _ i => visited (w.step e i),
    fun e _ i a => (half_pos ((R e).lo_pos i)).trans_le (w.length s p e i a).1,?_,?_⟩
  · intro a e _ z _ same i o
    have d := copies.tags a e z same
    have eq : refAt (f e) a = refAt (f z) a := by rw [refAt,refAt,site,site,d]
    have l := w.close e a
    rw [eq] at l
    have c := (dist_triangle_right _ _ _).trans (add_le_add l (w.close z a))
    have l₀ := seq.start a e e rfl i
    have l₁ := seq.start a z e same.symm i
    linarith only [mul_le_mul_of_nonneg_left c (zero_le_one.trans p),
      l₀,l₁,(R e).lo_pos i,(w.length s p e i o).1]
  intro a e _ z _ same i j lt m n
  linarith only [seq.gaps a e z same i j lt,(w.length s p z j n).1,
    mul_le_mul_of_nonneg_left (w.length s p e i m).2 (zero_le_one.trans p),(R z).lo_pos j]

omit [Fintype Z] in
theorem geometric (s : ContactOrder.band S) (p : 1 ≤ K)
    (test : ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {T : Table S Z n},
      Fintype.card Z ≤ LocalRings.slots S.label (Time S) → Valid T V univ L K → ThinAt V univ J) :
    LocalRings.Geometric (position S) (pairs S) L n J (16*K) := by
  intro Z β _ f V R n c a h
  obtain ⟨u₀,X,w⟩ := choices h
  have r := test n (w.valid s p c a)
  rwa [ThinAt,Log.Cut.Overlap.Thin,Log.Cut.Overlap.mass,card_univ] at r

end
end Voronoi.CoreTable
