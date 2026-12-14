import Voronoi.Exponent.PolarScales

/-!
# Drawing an angular class after the finite choices

The class in this file has fixed roles, ordered offsets and a common
frame. Every edge has the prescribed weak order at each possible
central slope. The test on the small graph turns that into the
strict order used in the drawing.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Layers
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {F : S.label → S.label → Prop} {x y : S.label}
variable {q b : ℕ}

structure RoleGraph (S : Sample E χ) (F : S.label → S.label → Prop)
    (r s : Fin (S.k+2)) : Prop where
  diff : r ≠ s
  color : ∀ ⦃x y⦄, F x y → S.color x = r ∧ S.color y = s

def Incident (F : S.label → S.label → Prop) (x : S.label) := ∃ y, either F x y

namespace RoleGraph

variable {r s : Fin (S.k+2)} (g : RoleGraph S F r s)
include g

theorem simple : Simple (either F) :=
  either_simple fun _ e => g.diff ((g.color e).1.symm.trans (g.color e).2)

theorem sides : Bipartite (either F) (fun x => S.color x = r) := by
  intro i j e
  dsimp only
  rcases e with e|e
  · rw [(g.color e).1,(g.color e).2]
    simp [g.diff.symm]
  · rw [(g.color e).2,(g.color e).1]
    simp [g.diff.symm]

theorem direct (e : either F x y) (l : S.color x = r) : F x y :=
  e.resolve_right fun h => g.diff (l.symm.trans (g.color h).2)

theorem roles {i : S.label} (e : F x y) (m : Incident F i) :
    S.color i = S.color x ∨ S.color i = S.color y := by
  obtain ⟨_,h|h⟩ := m
  · exact .inl ((g.color h).1.trans (g.color e).1.symm)
  · exact .inr ((g.color h).2.trans (g.color e).2.symm)

theorem sub {H : S.label → S.label → Prop} (inc : ∀ ⦃x y⦄, H x y → F x y) :
    RoleGraph S H r s := ⟨g.diff,fun _ _ h => g.color (inc h)⟩

end RoleGraph

namespace Polar

open Angular

variable {p : Parameters E q} {a c : Fin b → ℝ}
variable {f : Frame E} {L : S.label → Site E} {r s : Fin (S.k+2)}

def Ranked (S : Sample E χ) (F : S.label → S.label → Prop) :=
  ∀ ⦃i j k l⦄, F i j → F k l → ‖(S.L i).p‖ ≤ ‖(S.L l).p‖

theorem graph {S : Sample E} {F : S.label → S.label → Prop} {L : S.label → Site E}
    {r s : Fin (S.k+2)} (p : Parameters E q) (I : Intervals p a c) (roles : RoleGraph S F r s)
    (rank : Ranked S F) (same : ∀ i, (S.L i).Same (L i))
    (front : ∀ i, 0 ≤ inner ℝ (L i).u f.e)
    (t : Fin b) (T : Fin p.d.count ↪o Fin b) (earlier : ∀ k, t < T k)
    (first : ∀ ⦃x y⦄, F x y → Observation S f p (a t) (c t) x y)
    (hit : ∀ k, ∀ ⦃x y⦄, F x y → Observation S f p (a (T k)) (c (T k)) x y)
    (order : ∀ k, ∀ ⦃x y⦄, F x y → statistic f L (4*(a (T k)/2)) x ≤
      statistic f L (4*(a (T k)/2)) y) :
    Sparse univ F q 1 := by
  refine Sparse.of_graph _ roles.simple (Plane.GraphImage.excluded roles.simple ?_)
    (fun _ _ e => .inl e)
  intro V _ small
  let W := V.filter (Incident F)
  have size : W.card ≤ 9*q+6 := (card_filter_le _ _).trans small
  let left := fun i => S.color i = r
  have forward ⦃x y⦄ (e : edge (either F) left W x y) : F x y :=
    roles.direct e.2.2.1 e.2.2.2
  have ranks (i j k l) (e : edge (either F) left W i j) (g : edge (either F) left W k l) :
      ‖(L i).p‖ ≤ ‖(L l).p‖ := by
    rw [(same i).1,(same l).1]
    exact rank (forward e) (forward g)
  have near (k) (i) (hi : i ∈ W) : Small f (L i) p.ε (4*(a (T k)/2)) := by
    obtain ⟨j,e|e⟩ := (mem_filter.mp hi).2
    · exact two_observations I (earlier k) (first e) (hit k e) (same i) (front i)
    · exact two_observations I (earlier k) (first e).symm (hit k e).symm (same i) (front i)
  have spans := I.spans T
  have choice := spans.chosen (f:=f) p.d size le_rfl L p.tune.pos
    (fun k _ _ e => order k (forward e)) near (fun k _ _ e =>
      (hit k (forward e)).point same fun _ hi => roles.roles (forward e) (mem_filter.mp hi).2)
  obtain ⟨_,ok⟩ := choice
  have : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  obtain ⟨draw⟩ := ok.plane roles.simple roles.sides ranks p.tune p.tiny
    (fun _ _ ne => S.skew.different ne (same _) (same _))
  apply draw.extend
  exact fun _ hi _ hj g =>
    ⟨mem_filter.mpr ⟨hi,_,g⟩,mem_filter.mpr ⟨hj,_,g.symm⟩⟩

end Polar
end Voronoi.Exponent.Nearest
