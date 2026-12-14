import Voronoi.Exposure.PassageTrack

/-!
# Reading a displaced path in the ranks of the original lines
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow

variable {α : Type} {d q b n m k h : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}
open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}
variable {D : S.label → Site R3} {P : Plan S.L b h} {Z : Fin b → R3}

def Agrees (Y : Layout S) (P : Plan S.L b h) (V : Finset S.label)
    (i j : S.label) (w : Fin b → Finset S.label) (t : Fin b) :=
  ∀ c ∈ V, P.x t i < P.x t c → P.x t c < P.x t j →
    (P.scene t).side i j c = sign P.f Y.1 i j (here Y V i j w t) c

theorem agree (a : Chosen P s L H i j w) (r : Ranks P Y.1) (u : fit Y P V s L H i j w)
    (ord : InOrder P.f S.L V i j (P.X i j t) (P.H t)) :
    InOrder P.f Y.1 V i j (here Y V i j w t) (P.H t) ∧ Agrees Y P V i j w t := by
  rw [a.same] at ord
  constructor
  · intro c hc
    have e := (u.2 t).2.2 c
    have o := ord c hc
    exact ⟨fun l => e.1 (o.1 (r.back l)),fun l => e.2.1 (o.2 (r.back l))⟩
  · intro c hc l m
    change sign P.f S.L i j (P.X i j t) c = _
    rw [a.same]
    exact ((u.2 t).2.2 c).2.2 ((ord c hc).1 l) ((ord c hc).2 m)

def miss (d n : ℕ) := failures d 4 + (4*(1+1)+n)

theorem draw {safe : Safety S} (g : Good Y safe) (a : Chosen P s L H i j w)
    (r : Ranks P Y.1) (u : fit Y P V s L H i j w)
    (mi : i ∈ V) (mj : j ∈ V) (paths : Paths n) (small : V.card ≤ 4)
    (roles : ∀ c ∈ V, S.color c = S.color i ∨ S.color c = S.color j)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u) :
    Reach.Usually (miss d n) (fun t =>
      Draw P.f Y.1 V s i j (here Y V i j w t) (P.H t) ∧ Agrees Y P V i j w t) := by
  have wins (t) (good : Works S V L H t) : Win Y.1 V s i j (here Y V i j w t) := by
    have hit := (a.pass t).hit
    have z := g.pair (good i mi _ (a.pass t).first.2.2 _ _ hit mi mj roles)
    exact win z (Finset.Subset.refl _) mi mj hit.ne (u.2 t).1 (u.2 t).2.1
  have back := LinearSlice.filtered paths small P.f (here Y V i j w) wins
  refine ((good_steps small ord).and ((a.fly.orders small).and back)).imp ?_
  rintro t ⟨ok,o,v⟩
  obtain ⟨z,l,_,q⟩ := v ok
  obtain ⟨e,k⟩ := agree a r u o
  have f := u.1
  exact ⟨⟨wins t ok,f.first,f.last,e,LinearSlice.joins f.first f.last q (f.lo t) (f.hi l)⟩,k⟩

end Flow

end
end Voronoi.Exposure
