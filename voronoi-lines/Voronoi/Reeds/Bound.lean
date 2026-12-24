import Voronoi.Reeds.Turn

/-!
# Every later chord of a row with a larger name must be long
-/

namespace Voronoi.Reeds

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Pitch
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {names : ι × ι → Tape.Row s ℕ Unit}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {v₁ v₂ v₃ : Fin h}

theorem apart (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (x : 10^121*basic f i < basic f j) (y : basic f j ≤ 100*f.len j) :
    10^108*basic f i < f.len j ∧
    dist (f.pos i) (f.pos j) ≤ 10^55*(basic f i+f.len j) := by
  have t : dist (f.pos i) (f.pos j) ≤ 3*(basic f i+basic f j) := Slabs.motion mj mi a.symm false
  constructor <;> linarith only [x,y,t,Pointer.positive f mi,f.pl mj]

namespace View
variable (t : View s I b ε K₀ n m q₂ S₀ E₀ L₁ r₀ M c)
include t

theorem larger (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (v : Fin h) (o : u < w)
    (z : Tines.labels L₁ a₀ = Tines.labels L₁ c₀)
    (l : q₂ (r₀ u a₀).val < q₂ (r₀ u c₀).val) :
    10^108*basic f (r₀ v a₀).val < f.len (r₀ w c₀).val ∧
    dist (f.pos (r₀ v a₀).val) (f.pos (r₀ w c₀).val) ≤
      10^55*(basic f (r₀ v a₀).val+f.len (r₀ w c₀).val) := by
  have h := (r₀ w c₀).property
  have a := t.rows.common p q z v w
  have g : q₂ (r₀ u a₀).val < q₂ (r₀ w c₀).val := l.trans_eq (t.rows.fixed q u w)
  apply apart (t.data.mem (r₀ v a₀).property) (t.data.mem h) a
  · exact t.data.separate (r₀ v a₀).property h a ((t.rows.fixed p v u).trans_lt g)
  exact large_name t.data (r₀ u a₀).property h (t.rows.common p q z u w) g (t.ordered o p q)

end View

end
end Voronoi.Reeds
