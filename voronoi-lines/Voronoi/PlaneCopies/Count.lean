import Voronoi.PlaneCopies.Height
import Voronoi.LocalTilt.Uniform

/-!
# Ordered contacts for indexed edges
-/

namespace Voronoi.PlaneCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression Exposure.Flow Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}

/-- Actual observations of a pair in every row. There is no scale
hypothesis here. -/
structure Seen (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ) : Prop where
  copies : StarTriples.Bounded V T.l E L
  core : ∀ e ∈ E, S.Hit (T.C e) (T.l e).1 (T.l e).2
  outer : ∀ e ∈ E, ∀ i, S.Hit (T.X i e) (T.l e).1 (T.l e).2

theorem seen (p : Valid T V E L K) : Seen T V E L := ⟨p.copies,p.core,p.outer⟩

theorem Seen.sub (p : Seen T V E L) (s : H ⊆ E) : Seen T V H L :=
  ⟨p.copies.sub s,fun _ l => p.core _ (s l),fun _ l => p.outer _ (s l)⟩

theorem Seen.pick (p : Seen T V E L) (t : Fin b ↪o Fin n) : Seen (T.pick t) V E L :=
  ⟨p.copies,p.core,fun _ l i => p.outer _ l (t i)⟩

theorem Seen.roles (p : Seen T V E L)
    (test : ∀ F ⊆ E, ∀ {r s}, r ≠ s → Colors T F r s → ThinAt V F J) :
    ThinAt V E (16*J) :=
  LocalTilt.by_labels (T:=T) (fun _ m => (p.core _ m).ne_color) test

def contact (T : Table S Z n) (i : Fin n) (e : Z) (a : Bool) :=
  S.Q (T.X i e) (T.label e a)

/-- Compare the two contacts of any edge with both contacts of an
edge within k steps in the line graph, using a fixed direction. -/
def Separated (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (U : R3) (k : ℕ) :=
  ∀ ⦃x y⦄, Walk V E x k y → ∀ ⦃i j⦄, i < j → ∀ a o,
    inner ℝ (contact T i x a) U < inner ℝ (contact T j y o) U

theorem Separated.sub (w : Separated T V E U k) (p : H ⊆ E) : Separated T V H U k :=
  fun _ _ h => w (h.sub p)

theorem roles (p : Seen T V E L) (simple : Simple V T.l E)
    (ne : r ≠ s) (colors : Colors T E r s) :
    SlicePlans.Roles S (label T.l) (graph V E) r s := by
  refine ⟨ne,?_,?_⟩
  · intro j h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    exact ⟨(congrArg S.color (vertex_label p.copies m false)).trans (colors x m).1,
      (congrArg S.color (vertex_label p.copies m true)).trans (colors x m).2⟩
  intro a e m g w t d
  obtain ⟨x,j,rfl⟩ := mem_image.mp m
  obtain ⟨y,l,rfl⟩ := mem_image.mp w
  exact GraphCopies.diff p.copies simple j l t d

def records (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) :=
  assign V E (fun e i => T.X i e)

theorem contacts (p : Seen T V E L) (simple : Simple V T.l E) (m : x ∈ E)
    (i : Fin n) : records T V E (edge V E x) i = T.X i x :=
  congrFun (GraphCopies.read _ p.copies simple m) i

end
end Voronoi.PlaneCopies
