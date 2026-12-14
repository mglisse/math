import Voronoi.Exposure.PassageRank

/-!
# The actual records and the displaced observations for one moving pair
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

def here (Y : Layout S) (V : Finset S.label) (i j : S.label)
    (w : Fin b → Finset S.label) (t : Fin b) :=
  Y.2 (w t,i,j,V)

def fit (Y : Layout S) (P : Plan S.L b h) (V : Finset S.label) (s : S.label → Bool)
    (L H : Fin b → ℝ) (i j : S.label) (w : Fin b → Finset S.label) :=
  Flight P.f Y.1 i j (here Y V i j w) P.H ∧
  ∀ t, Within (s i) (L t) (H t) (Y.1 i) (here Y V i j w t) ∧
    Within (s j) (L t) (H t) (Y.1 j) (here Y V i j w t) ∧
    ∀ c, Keep P.f S (w t) i j c Y.1 (here Y V i j w t)

structure Chosen (P : Plan S.L b h) (s : S.label → Bool) (L H : Fin b → ℝ)
    (i j : S.label) (w : Fin b → Finset S.label) : Prop where
  pass : ∀ t, Pass S s i j (w t) (L t) (H t)
  same : ∀ t, P.X i j t = S.X (w t)
  fly : Flight P.f S.L i j (P.X i j) P.H

theorem flight (a : Chosen P s L H i j w) (V : Finset S.label) (up : Active S P.f.U) :
    ∀ᶠ Y in 𝓝 (start S), Flight P.f Y.1 i j (here Y V i j w) P.H := by
  let val (k : S.label) (t) (Y : Layout S) := P.f.Z ((Y.1 k).foot (here Y V i j w t))
  have ct (k t) : ContinuousAt (val k t) (start S) := by
    unfold val View.Z Site.foot Site.atStation Site.station here
    fun_prop
  have eq (k t) : val k t (start S) = P.f.Z ((S.L k).foot (P.X i j t)) := by
    rw [a.same]
    rfl
  have before : ∀ᶠ Y in 𝓝 (start S), ∀ t, val i t Y < P.H t ∧ val j t Y < P.H t := by
    refine eventually_all.mpr fun t => ?_
    exact ((ct i t).eventually_lt_const ((eq i t).trans_lt (a.fly.lo t).1)).and
      ((ct j t).eventually_lt_const ((eq j t).trans_lt (a.fly.lo t).2))
  have after : ∀ᶠ Y in 𝓝 (start S), ∀ t u, t < u → P.H t < val i u Y ∧ P.H t < val j u Y := by
    simp only [eventually_all,eventually_and]
    exact fun t u l =>
      ⟨(ct i u).eventually_const_lt ((a.fly.hi l).1.trans_eq (eq i u).symm),
       (ct j u).eventually_const_lt ((a.fly.hi l).2.trans_eq (eq j u).symm)⟩
  filter_upwards [ranks P up,before,after] with Y q r w
  exact ⟨q.1 _,q.1 _,r,fun _ _ => w _ _⟩

theorem fits (a : Chosen P s L H i j w) (V : Finset S.label) (up : Active S P.f.U) :
    ∀ᶠ Y in 𝓝 (start S), fit Y P V s L H i j w := by
  refine eventually_and.mpr ⟨flight a V up,eventually_all.mpr fun t => ?_⟩
  let val (Y : Layout S) := (Y.1,here Y V i j w t)
  have c : Continuous val := by unfold val here; fun_prop
  have m := c.continuousAt (x:=start S)
  have p := a.pass t
  have q : ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X (w t)),
      Within (s i) (L t) (H t) (z.1 i) z.2 ∧ Within (s j) (L t) (H t) (z.1 j) z.2 ∧
        ∀ c, Keep P.f S (w t) i j c z.1 z.2 :=
    p.first.near.and (p.second.near.and (eventually_all.mpr fun c => keep p.hit (up c)))
  exact m.eventually q

end Flow

end
end Voronoi.Exposure
