import Voronoi.MonotoneSlice.Plan
import Voronoi.Exposure.PassageHorizontal

/-!
# A common direction in the arbitrary-position argument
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

def required (d n J : ℕ) := MonotoneSlice.need (miss d n + miss d n) J

theorem forward (roles : RoleGraph S F r r') (f : View) (up : Active S f.U)
    (paths : Paths n)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (cap : 2^h ≤ Towers.tower J)
    (many : required d n J ≤ b)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u) (height : StrictMono B)
    (apart : ∀ t, Function.Injective (fun i => (f.loc (S.L i) (B t)).re))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Both S f.U s L H B i j t W)
    (inc : ∀ ⦃i j⦄, F i j → ∀ t, (f.loc (S.L i) (B t)).re < (f.loc (S.L j) (B t)).re) :
    Sparse univ F q (MonotoneSlice.fee b (miss d n + miss d n) J) := by
  choose! w data using fun i j (g : F i j) t => pass g t
  let P : Plan S.L b h := ⟨f,B,height,fun i j t => S.X (w i j t),
    (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans size,apart⟩
  refine MonotoneSlice.physical P (left:=fun i => S.color i = r)
    (checks (P:=P) (s:=s) roles paths up ord ?_) cap many
    (fun _ _ g => ⟨(roles.color g).1,fun e => roles.diff (e.symm.trans (roles.color g).2)⟩)
    inc
  intro i j g
  let e := data i j g
  exact ⟨w i j,fun t => (e t).1,fun t => rfl,up _,up _,
    fun t => ⟨(e t).2.1.2.1,(e t).2.2.2.1⟩,
    fun t u l => ⟨(e u).2.1.2.2 t l,(e u).2.2.2.2 t l⟩⟩

end Flow.StraightSlice

end
end Voronoi.Exposure
