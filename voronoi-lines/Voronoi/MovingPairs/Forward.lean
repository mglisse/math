import Voronoi.MovingCuts.Limits
import Voronoi.LinearSlice.Horizontal

/-!
# Strict pair witnesses moving in a common direction
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h J : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}
variable {n₀ m₀ : ℕ}

def need (n J : ℕ) := MonotoneSlice.need (Plan.losses n) J

variable [Fintype α] [DecidableEq α]

theorem forward (f : View) (paths : Paths n)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h) (cap : 2^h ≤ Towers.tower J)
    (many : need n J < b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (height : StrictMono B)
    (apart : ∀ t, Function.Injective (fun i => (f.loc (A i) (B t)).re))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ X, Both f.U A V s L R B i j t X)
    (inc : ∀ ⦃i j⦄, F i j → ∀ t, (f.loc (A i) (B t)).re < (f.loc (A j) (B t)).re) :
    Sparse univ F q (MonotoneSlice.fee b (Plan.losses n) J) := by
  choose! X w using fun i j (d : F i j) t => pass d t
  let p : Plan A b h := ⟨f,B,height,X,
    (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans size,apart⟩
  let t₀ : Fin b := ⟨0,(Nat.zero_le _).trans_lt many⟩
  refine MonotoneSlice.skew p sk paths cap (Nat.le_of_succ_le many) lr (s:=s) (V:=V) ?_ inc
  intro i j g
  let e := w i j g
  exact ⟨fun t => (e t).1.win,(e t₀).2.1.1,(e t₀).2.2.1,
    fun t => ⟨(e t).2.1.2.1,(e t).2.2.2.1⟩,
    fun t u l => ⟨(e u).2.1.2.2 t l,(e u).2.2.2.2 t l⟩⟩

end
end Voronoi.MovingPairs
