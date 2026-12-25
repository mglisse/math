import Voronoi.LocalFrames.Measures

/-!
# The first observation fixes the tilts on the entire test
-/

namespace Voronoi.LocalFrames

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale Exposure Sectors
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k x y z u v a : S.label} {r s : Fin (S.k+2)} {V : Finset S.label}
variable {Y : Layout S} {safe : Safety S} {F : S.label → S.label → Prop}
variable {L : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {W : Finset (S.label × S.label)} {o : Bool}
open Ribbon (Edges Rows)
variable {row : Rows S F n} {g : Prepared Y p row b o}

theorem flip {f : Frame R3} {A C : ℝ} {X : R3}
    (h : Polar.Window L f p A C x y X) : Polar.Window L f p A C y x X :=
  ⟨⟨h.1.height,h.1.pos,h.1.cap,fun _ e => h.1.small _ e.symm⟩,h.2⟩

theorem small (g : Prepared Y p row b o) {t z : Fin b} (lt : z < t)
    (w : live F i) : Small g.f (directed Y.1 o i) p.ε (theta g t) := by
  obtain ⟨j,e|e⟩ := w
  · let a : Edges S F := ⟨(i,j),e⟩
    have q := (g.sees t a).sees.hit
    exact Polar.Window.close g.seq lt (g.kept z a ∅) (g.kept t a ∅)
      (Sectors.same _ _ i) (g.front _ q.mem _ q.left)
  let a : Edges S F := ⟨(j,i),e⟩
  have q := (g.sees t a).sees.hit
  exact Polar.Window.close g.seq lt (flip (g.kept z a ∅)) (flip (g.kept t a ∅))
    (Sectors.same _ _ i) (g.front _ q.mem _ q.right)

theorem at_row (g : Prepared Y p row b o) (t : Fin b) (e : Edges S F) :
    Polar.Window S.L g.f p (g.A t) (g.C t) e.val.1 e.val.2 (S.X (row (g.step t) e)) :=
  (g.sees t e).window

theorem distinct {t u : Fin b} {x : ℝ}
    (a : x ∈ Set.Icc (g.A t) (g.C t)) (c : x ∈ Set.Icc (g.A u) (g.C u)) : t = u := by
  have cmp (i j : Fin b) (v : x ∈ Set.Icc (g.A i) (g.C i)) (w : x ∈ Set.Icc (g.A j) (g.C j)) :
      ¬ i < j := by
    intro e
    linarith only [v.2,w.1,g.seq.sep e,mul_le_mul_of_nonneg_right p.large
      (g.seq.positive i).le,g.seq.positive i]
  exact le_antisymm (not_lt.mp (cmp u t c a)) (not_lt.mp (cmp t u a c))

end
end Voronoi.LocalFrames
