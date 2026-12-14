import Voronoi.Exposure.PassageSign

/-!
# Preserving the ranks and the signs of all strict comparisons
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

def Ranks (P : Plan S.L b h) (D : S.label → Site R3) :=
  (∀ i, P.f.up (D i)) ∧ ∀ t i j, P.x t i < P.x t j →
    (P.f.loc (D i) (P.H t)).re < (P.f.loc (D j) (P.H t)).re

theorem Ranks.back (r : Ranks P D)
    (lt : (P.f.loc (D i) (P.H t)).re < (P.f.loc (D j) (P.H t)).re) : P.x t i < P.x t j := by
  refine lt_of_not_ge fun h => ?_
  rcases h.eq_or_lt with e|e
  · have eq : j = i := P.apart t e
    exact lt.ne (congrArg (fun k => (P.f.loc (D k) (P.H t)).re) eq.symm)
  exact lt.not_ge (r.2 t _ _ e).le

theorem ranks (P : Plan S.L b h) (up : Active S P.f.U) :
    ∀ᶠ Y in 𝓝 (start S), Ranks P Y.1 := by
  simp only [Ranks,eventually_and,eventually_all]
  constructor
  · intro i
    have c : Continuous (fun Y : Layout S => inner ℝ (Y.1 i).u P.f.U) := by fun_prop
    exact (c.continuousAt (x:=start S)).eventually_ne (up i)
  · intro t i j lt
    have c (i) : ContinuousAt (fun Y : Layout S => (P.f.loc (Y.1 i) (P.H t)).re) (start S) := by
      unfold View.loc View.xy
      simp only
      unfold place Site.atStation
      have u : inner ℝ ((start S).1 i).u P.f.U ≠ 0 := up i
      fun_prop (disch := assumption)
    exact (c i).eventually_lt (c j) lt

def Keep (f : View) (S : Sample R3 (some d)) (W : Finset S.label) (i j c : S.label)
    (D : S.label → Site R3) (X : R3) :=
  (f.dx (S.L c) (S.Q W i) < 0 → f.dx (D c) ((D i).foot X) < 0) ∧
  (0 < f.dx (S.L c) (S.Q W j) → 0 < f.dx (D c) ((D j).foot X)) ∧
  (f.dx (S.L c) (S.Q W i) < 0 → 0 < f.dx (S.L c) (S.Q W j) →
    sign f S.L i j (S.X W) c = sign f D i j X c)

theorem keep (hit : S.Hit W i j) (up : f.up (S.L c)) :
    ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X W), Keep f S W i j c z.1 z.2 := by
  have x (i) : ContinuousAt (fun z : (S.label → Site R3) × R3 =>
      f.dx (z.1 c) ((z.1 i).foot z.2)) (S.L,S.X W) := by
    unfold View.dx View.xy View.loc
    simp only
    unfold place Site.foot Site.atStation View.Z Site.station
    have u : inner ℝ (S.L c).u f.U ≠ 0 := up
    fun_prop (disch := assumption)
  simp only [Keep,eventually_and,eventually_all]
  refine ⟨fun h => (x i).eventually_lt_const h,fun h => (x j).eventually_const_lt h,?_⟩
  intro l r
  have b := det (i:=i) (j:=j) (X:=S.X W) up
  rcases (nonzero hit up l r).lt_or_gt with h|h
  · filter_upwards [b.eventually_lt_const h] with z u
    exact (decide_eq_false h.not_ge).trans (decide_eq_false u.not_ge).symm
  · filter_upwards [b.eventually_const_lt h] with z u
    exact (decide_eq_true h.le).trans (decide_eq_true u.le).symm

end Flow

end
end Voronoi.Exposure
