import Voronoi.MonotoneSlice.Forward

/-!
# Removing the prescribed orientation of the horizontal ranks
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow.StraightSlice

variable {α : Type} {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}

def horizontal (d n J : ℕ) := Fintype.card Bool * required d n J + 1
def orderCost (d n J b : ℕ) := Fintype.card Bool ^ b * MonotoneSlice.fee (required d n J+1) (miss d n + miss d n) J

theorem vertical (roles : RoleGraph S F r r') (unit : ‖U‖ = 1) (up : Active S U)
    (paths : Paths n)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (cap : 2^h ≤ Towers.tower J)
    (many : horizontal d n J ≤ b)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u) (height : StrictMono B)
    (ne : ∀ t i j, i ≠ j → place (S.L i) U (B t) ≠ place (S.L j) U (B t))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Both S U s L H B i j t W) :
    Sparse univ F q (orderCost d n J b) := by
  obtain ⟨f,rfl,apart⟩ := View.separated unit B ne
  let x (t) i := (f.loc (S.L i) (B t)).re
  let C (d : Bool) (t) i j := if d then x t i < x t j else x t j < x t i
  refine Sparse.steps (m:=required d n J) C many ?_ ?_
  · intro i j g t
    have a : i ≠ j := fun z => roles.diff
      ((roles.color g).1.symm.trans ((congrArg S.color z).trans (roles.color g).2))
    rcases ((apart t).ne a).lt_or_gt with a|a
    · exact ⟨true,a⟩
    · exact ⟨false,a⟩
  intro e v
  have b' := height.comp v.strictMono
  have ap (t) := apart (v t)
  have gaps' ⦃a z⦄ (e : a < z) : H (v a) < L (v z) := ord (v.strictMono e)
  cases e
  · let T (j i) := F i j ∧ ∀ t, C false (v t) i j
    refine (forward (J:=J) (F:=T) (B:=B ∘ v) (L:=L ∘ v) (H:=H ∘ v) (s:=s)
      ⟨roles.diff.symm,fun _ _ g => (roles.color g.1).symm⟩
      f up paths size cap (Nat.le_succ _) gaps' b' ap ?_ (fun _ _ g => g.2)).symm
    intro j i g t
    obtain ⟨W,p⟩ := pass g.1 (v t)
    exact ⟨W,(Both.sub v p).flip⟩
  · refine forward (J:=J) (B:=B ∘ v) (L:=L ∘ v) (H:=H ∘ v) (s:=s)
      ⟨roles.diff,fun _ _ g => roles.color g.1⟩
      f up paths size cap (Nat.le_succ _) gaps' b' ap ?_ (fun _ _ g => g.2)
    intro i j g t
    obtain ⟨W,p⟩ := pass g.1 (v t)
    exact ⟨W,Both.sub v p⟩

end Flow.StraightSlice

end
end Voronoi.Exposure
