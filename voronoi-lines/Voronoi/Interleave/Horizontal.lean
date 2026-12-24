import Voronoi.Interleave.Cost
import Voronoi.Exposure.PassageHorizontal

/-!
# Moving pairs with a common travel direction

The local rank test goes directly to the colored graph theorem.
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow.Iterated

variable {how : WalkTest.Method}
variable {α : Type} {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}


def need (how : WalkTest.Method) (d n J : ℕ) := Interleave.layers how (miss d n + miss d n) J

theorem forward (roles : RoleGraph S F r r') (f : View) (up : Active S f.U)
    (paths : Paths n)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (many : need how d n J ≤ b)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u) (height : StrictMono B)
    (apart : ∀ t, Function.Injective (fun i => (f.loc (S.L i) (B t)).re))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Both S f.U s L H B i j t W)
    (inc : ∀ ⦃i j⦄, F i j → ∀ t, (f.loc (S.L i) (B t)).re < (f.loc (S.L j) (B t)).re) :
    Sparse univ F q (Interleave.fee how b J h) := by
  choose! w data using fun i j (g : F i j) t => pass g t
  let P : Plan S.L b h := ⟨f,B,height,fun i j t => S.X (w i j t),
    (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans size,apart⟩
  refine Interleave.finish (how:=how) (r:=J) (left:=fun i => S.color i = r)
    (checks (P:=P) (s:=s) roles paths up ord ?_) many
    (fun _ _ g => ⟨(roles.color g).1,fun e => roles.diff (e.symm.trans (roles.color g).2)⟩)
    (fun _ _ g t => P.lt.mpr (inc g t))
  intro i j g
  let e := data i j g
  exact ⟨w i j,fun t => (e t).1,fun t => rfl,up _,up _,
    fun t => ⟨(e t).2.1.2.1,(e t).2.2.2.1⟩,
    fun t u l => ⟨(e u).2.1.2.2 t l,(e u).2.2.2.2 t l⟩⟩

def horizontal (how : WalkTest.Method) (d n J : ℕ) := Fintype.card Bool * need how d n J + 1
def orderCost (how : WalkTest.Method) (d n J b h : ℕ) := Fintype.card Bool ^ b * Interleave.fee how (need how d n J+1) J h

theorem vertical (roles : RoleGraph S F r r') (unit : ‖U‖ = 1) (up : Active S U)
    (paths : Paths n)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (many : horizontal how d n J ≤ b)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u) (height : StrictMono B)
    (ne : ∀ t i j, i ≠ j → place (S.L i) U (B t) ≠ place (S.L j) U (B t))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Both S U s L H B i j t W) :
    Sparse univ F q (orderCost how d n J b h) := by
  obtain ⟨f,rfl,apart⟩ := View.separated unit B ne
  let x (t) i := (f.loc (S.L i) (B t)).re
  let C (d : Bool) (t) i j := if d then x t i < x t j else x t j < x t i
  refine Sparse.steps (m:=need how d n J) C many ?_ ?_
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
    refine (forward (how:=how) (J:=J) (F:=T) (B:=B ∘ v) (L:=L ∘ v) (H:=H ∘ v) (s:=s)
      ⟨roles.diff.symm,fun _ _ g => (roles.color g.1).symm⟩
      f up paths size (Nat.le_succ _) gaps' b' ap ?_ (fun _ _ g => g.2)).symm
    intro j i g t
    obtain ⟨W,p⟩ := pass g.1 (v t)
    exact ⟨W,(Both.sub v p).flip⟩
  · refine forward (how:=how) (J:=J) (B:=B ∘ v) (L:=L ∘ v) (H:=H ∘ v) (s:=s)
      ⟨roles.diff,fun _ _ g => roles.color g.1⟩
      f up paths size (Nat.le_succ _) gaps' b' ap ?_ (fun _ _ g => g.2)
    intro i j g t
    obtain ⟨W,p⟩ := pass g.1 (v t)
    exact ⟨W,Both.sub v p⟩


end Flow.Iterated

end
end Voronoi.Exposure
