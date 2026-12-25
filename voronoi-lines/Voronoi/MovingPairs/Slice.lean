import Voronoi.MovingPairs.Forward

/-!
# Either orientation in a common direction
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

def horizontal (n J : ℕ) := Fintype.card Bool * need n J + 1
def orderCost (n J b : ℕ) := (Fintype.card Bool)^b * MonotoneSlice.fee (need n J+1) (Plan.losses n) J

variable [Fintype α] [DecidableEq α]

theorem vertical (unit : ‖U‖ = 1) (paths : Paths n)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h) (cap : 2^h ≤ Towers.tower J)
    (many : horizontal n J ≤ b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (height : StrictMono B)
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ X, Both U A V s L R B i j t X) :
    Sparse univ F q (orderCost n J b) := by
  obtain ⟨f,rfl,apart⟩ := View.choose sk unit B
  let x (t) i := (f.loc (A i) (B t)).re
  let C (d : Bool) (t) i j := if d then x t i < x t j else x t j < x t i
  refine Sparse.steps (m:=need n J) C many ?_ ?_
  · intro i j g t
    have ne : i ≠ j := fun z => (lr g).2 (z ▸ (lr g).1)
    rcases ((apart t).ne ne).lt_or_gt with a|a
    · exact ⟨true,a⟩
    · exact ⟨false,a⟩
  intro d r
  have b' := height.comp r.strictMono
  have ap (t) := apart (r t)
  cases d
  · let T (j i) := F i j ∧ ∀ t, C false (r t) i j
    refine (forward (J:=J) (F:=T) (left:=fun i => ¬left i) (B:=B ∘ r) (L:=L ∘ r) (R:=R ∘ r)
      (V:=V) (s:=s) f paths sk size cap (Nat.lt_succ_self _)
      (fun _ _ g => ⟨(lr g.1).2,not_not.mpr (lr g.1).1⟩)
      b' ap ?_ (fun _ _ g => g.2)).symm
    intro j i g t
    obtain ⟨X,p⟩ := pass g.1 (r t)
    exact ⟨X,(Both.sub r p).flip⟩
  · refine forward (J:=J) (B:=B ∘ r) (L:=L ∘ r) (R:=R ∘ r) (V:=V) (s:=s)
      f paths sk size cap (Nat.lt_succ_self _) (fun _ _ g => lr g.1)
      b' ap ?_ (fun _ _ g => g.2)
    intro i j g t
    obtain ⟨X,p⟩ := pass g.1 (r t)
    exact ⟨X,Both.sub r p⟩

end
end Voronoi.MovingPairs
