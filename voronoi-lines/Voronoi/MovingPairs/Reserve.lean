import Voronoi.MovingPairs.Wall

/-!
# Choosing a common pole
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

open Log Log.Sweep

variable {Z : Wall R3} [Fintype α] [DecidableEq α]

def poles (n₀ m J : ℕ) := Fintype.card Bool * panels n₀ m J + 1

def sideCost (n₀ m₀ m J : ℕ) :=
  (Fintype.card Bool)^(poles n₀ m J) * planes n₀ m₀ m (panels n₀ m J+1) J

theorem one (supply : PlaneCuts.Supply n₀ m₀) (seed : Frame R3) (codes : Gate.Codes R3 m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (cap : 2^h ≤ Towers.tower J)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    {L H : Fin (poles n₀ m J+1) → ℝ}
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, through Z A V s x y (L t) (H t)) :
    Sparse univ F q (sideCost n₀ m₀ m J) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun _ _ g => used ⟨_,_,g⟩
  obtain ⟨i,j,f⟩ := used
  obtain ⟨_,early,first⟩ := pass f 0
  obtain ⟨R,test⟩ := Wall.reserve seed sk early first
  let C := fun (j : Bool) (t : Fin (poles n₀ m J)) x y =>
    ∃ X, Step (R j) A V s x y X (L t.succ) (H t.succ)
  refine Sparse.steps (m:=panels n₀ m J) C (Nat.lt_succ_self _) ?_ ?_
  · intro x y g t
    obtain ⟨X,p,split⟩ := pass g t.succ
    obtain ⟨r,h⟩ := test p (ord (Fin.succ_pos t)) split
    exact ⟨r,X,h⟩
  · intro a d
    exact finish (J:=J) (G:=R a) (s:=s) (V:=V) (L:=fun i => L (d i).succ) (H:=fun i => H (d i).succ)
      supply codes sk size cap (Nat.le_succ _) (fun _ _ g => lr g.1)
      (fun _ _ lt => ord (Fin.succ_lt_succ_iff.mpr (d.strictMono lt))) (fun _ _ g => g.2)

end
end Voronoi.MovingPairs
