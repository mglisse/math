import Voronoi.Exposure.PassageThrough

/-!
# Choosing a common horizontal order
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

def Both (S : Sample R3 (some d)) (U : R3) (s : S.label → Bool)
    (L H B : Fin b → ℝ) (i j : S.label) (t : Fin b) (W : Finset S.label) :=
  Pass S s i j W (L t) (H t) ∧ Track U B (S.L i) t (S.X W) ∧ Track U B (S.L j) t (S.X W)

theorem Both.sub {t : Fin k} (r : Fin k ↪o Fin b) (w : Both S U s L H B i j (r t) W) :
    Both S U s (L ∘ r) (H ∘ r) (B ∘ r) i j t W :=
  ⟨w.1,w.2.1.sub r rfl,w.2.2.sub r rfl⟩

theorem Both.flip (w : Both S U s L H B i j t W) :
    Both S U s L H B j i t W := ⟨w.1.flip,w.2.2,w.2.1⟩

theorem forward (roles : RoleGraph S F r r') (f : View) (up : Active S f.U)
    (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (many : need d n m ≤ b)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u) (height : StrictMono B)
    (apart : ∀ t, Function.Injective (fun i => (f.loc (S.L i) (B t)).re))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Both S f.U s L H B i j t W)
    (inc : ∀ ⦃i j⦄, F i j → ∀ t, (f.loc (S.L i) (B t)).re < (f.loc (S.L j) (B t)).re) :
    Sparse univ F q (price d n m h) := by
  choose! w data using fun i j (g : F i j) t => pass g t
  let P : Plan S.L b h := ⟨f,B,height,fun i j t => S.X (w i j t),
    (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans size,apart⟩
  refine count (P:=P) (s:=s) roles paths codes size many up ord ?_ inc
  intro i j g
  let e := data i j g
  exact ⟨w i j,fun t => (e t).1,fun t => rfl,up _,up _,
    fun t => ⟨(e t).2.1.2.1,(e t).2.2.2.1⟩,
    fun t u l => ⟨(e u).2.1.2.2 t l,(e u).2.2.2.2 t l⟩⟩

def horizontal (d n m : ℕ) := Fintype.card Bool * need d n m + 1
def orderCost (d n m b h : ℕ) := Fintype.card Bool ^ b * price d n m h

theorem vertical (roles : RoleGraph S F r r') (unit : ‖U‖ = 1) (up : Active S U)
    (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (many : horizontal d n m ≤ b)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u) (height : StrictMono B)
    (ne : ∀ t i j, i ≠ j → place (S.L i) U (B t) ≠ place (S.L j) U (B t))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Both S U s L H B i j t W) :
    Sparse univ F q (orderCost d n m b h) := by
  obtain ⟨f,rfl,apart⟩ := View.separated unit B ne
  let x (t) i := (f.loc (S.L i) (B t)).re
  let C (d : Bool) (t) i j := if d then x t i < x t j else x t j < x t i
  refine Sparse.steps (m:=need d n m) C many ?_ ?_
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
    refine (forward (F:=T) (B:=B ∘ v) (L:=L ∘ v) (H:=H ∘ v) (s:=s)
      ⟨roles.diff.symm,fun _ _ g => (roles.color g.1).symm⟩
      f up paths codes size (Nat.le_succ _) gaps' b' ap ?_ (fun _ _ g => g.2)).symm
    intro j i g t
    obtain ⟨W,p⟩ := pass g.1 (v t)
    exact ⟨W,(Both.sub v p).flip⟩
  · refine forward (B:=B ∘ v) (L:=L ∘ v) (H:=H ∘ v) (s:=s)
      ⟨roles.diff,fun _ _ g => roles.color g.1⟩
      f up paths codes size (Nat.le_succ _) gaps' b' ap ?_ (fun _ _ g => g.2)
    intro i j g t
    obtain ⟨W,p⟩ := pass g.1 (v t)
    exact ⟨W,Both.sub v p⟩

end Flow

end
end Voronoi.Exposure
