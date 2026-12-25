import Voronoi.LocalFrames.Clean

/-!
# A consistent orientation, reference order and offset sign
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

variable {t z : Fin b}

theorem Regular.order (w : Regular g t) (lt : z < t) (good : Good Y safe)
    (meas : Measures S row W (directed Y.1 o)) (a : F i j) :
    statistic g.f (directed Y.1 o) (theta g t) i < statistic g.f (directed Y.1 o) (theta g t) j := by
  let e : Edges S F := ⟨(i,j),a⟩
  exact (w.stations lt good (fst a) (snd a) (g.sees t e).sees.hit.ne e).mp
    (meas.forward _ e)

theorem Regular.earlier (w : Regular g t) (lt : z < t) (good : Good Y safe)
    (meas : Measures S row W (directed Y.1 o)) (a : (i,j) ∈ W) :
    ∃ x, F x j ∧ statistic g.f (directed Y.1 o) (theta g t) x <
      statistic g.f (directed Y.1 o) (theta g t) i := by
  obtain ⟨x,u,ne,order⟩ := meas.ref a
  obtain ⟨e,v⟩ := order (g.step t)
  exact ⟨_,u,(w.stations lt good (fst u) (fst (meas.sub a)) ne e).mp v⟩

theorem Regular.division (w : Regular g t) (lt : z < t)
    (meas : Measures S row W (directed Y.1 o)) :
    (∀ ⦃x b⦄, F x b → AngleRules.offset (directed Y.1 o) b ≤ 2*AngleRules.offset (directed Y.1 o) x) ∨
    ((∀ ⦃x b⦄, F x b → 2*AngleRules.offset (directed Y.1 o) x < AngleRules.offset (directed Y.1 o) b) ∧
     ∀ ⦃x b h l⦄, F x b → F h l → 0 < P g.f (directed Y.1 o) (theta g t) x b →
       0 < P g.f (directed Y.1 o) (theta g t) h l) := by
  rcases meas.division with f|⟨f,s⟩
  · exact .inl f
  refine .inr ⟨f,?_⟩
  intro i j k l a b h
  let e : Edges S F := ⟨(i,j),a⟩
  let u : Edges S F := ⟨(k,l),b⟩
  exact (w.offsets lt b (f b) u).mp (s _ e u ((w.offsets lt a (f a) e).mpr h))

end
end Voronoi.LocalFrames
