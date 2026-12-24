import Voronoi.Interleave.Cost
import Voronoi.LinearSlice.Horizontal

/-!
# A direct moving-pair theorem for a graph on skew lines

For a fixed direction, use the projection order test on a common
orientation. This estimate does not need labels outside the graph.
-/

namespace Voronoi.Movers

open LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h J : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}

def need (n J : ℕ) := Interleave.layers .compression (Plan.losses n) J

variable [Fintype α] [DecidableEq α]

theorem forward (f : View) (paths : Paths n)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h) (many : need n J < b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (height : StrictMono B)
    (apart : ∀ t, Function.Injective (fun i => (f.loc (A i) (B t)).re))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ X, Both f.U A V s L R B i j t X)
    (inc : ∀ ⦃i j⦄, F i j → ∀ t, (f.loc (A i) (B t)).re < (f.loc (A j) (B t)).re) :
    Sparse univ F q (Interleave.fee .compression b J h) := by
  choose! X w using fun i j (d : F i j) t => pass d t
  let p : Plan A b h := ⟨f,B,height,X,
    (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans size,apart⟩
  let t₀ : Fin b := ⟨0,(Nat.zero_le _).trans_lt many⟩
  refine Interleave.finish (how:=.compression) (r:=J) (p.checks (s:=s) (V:=V) t₀ sk paths ?_)
    (Nat.le_of_succ_le many) lr (fun _ _ g t => p.lt.mpr (inc g t))
  intro i j g
  let e := w i j g
  exact ⟨fun t => (e t).1.win,(e t₀).2.1.1,(e t₀).2.2.1,
    fun t => ⟨(e t).2.1.2.1,(e t).2.2.2.1⟩,
    fun t u l => ⟨(e u).2.1.2.2 t l,(e u).2.2.2.2 t l⟩⟩

def horizontal (n J : ℕ) := Fintype.card Bool * need n J + 1
def orderCost (n J b h : ℕ) := (Fintype.card Bool)^b * Interleave.fee .compression (need n J+1) J h

theorem vertical (unit : ‖U‖ = 1) (paths : Paths n)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h) (many : horizontal n J ≤ b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (height : StrictMono B)
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ X, Both U A V s L R B i j t X) :
    Sparse univ F q (orderCost n J b h) := by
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
      (V:=V) (s:=s) f paths sk size (Nat.lt_succ_self _)
      (fun _ _ g => ⟨(lr g.1).2,not_not.mpr (lr g.1).1⟩)
      b' ap ?_ (fun _ _ g => g.2)).symm
    intro j i g t
    obtain ⟨X,p⟩ := pass g.1 (r t)
    exact ⟨X,(Both.sub r p).flip⟩
  · refine forward (J:=J) (B:=B ∘ r) (L:=L ∘ r) (R:=R ∘ r) (V:=V) (s:=s)
      f paths sk size (Nat.lt_succ_self _) (fun _ _ g => lr g.1)
      b' ap ?_ (fun _ _ g => g.2)
    intro i j g t
    obtain ⟨X,p⟩ := pass g.1 (r t)
    exact ⟨X,Both.sub r p⟩

end
end Voronoi.Movers
