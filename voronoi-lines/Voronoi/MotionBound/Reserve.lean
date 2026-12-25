import Voronoi.MotionBound.Layout

/-!
# Choosing the projection after an initial observation
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow.Single

variable {α : Type} {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

variable {n₀ m₀ : ℕ}
open MovingPairs (Options)

open Log

def poles (n₀ d m J : ℕ) := Fintype.card Bool * panels n₀ d m J + 1

def sideCost (n₀ m₀ d m J : ℕ) :=
  Fintype.card Bool ^ poles n₀ d m J * planes n₀ m₀ d m (panels n₀ d m J+1) J

theorem one (supply : PlaneCuts.Supply n₀ m₀) (roles : RoleGraph S F r r') (codes : Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h)
    (cap : 2^h ≤ Towers.tower J)
    {L H : Fin (poles n₀ d m J+1) → ℝ}
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, ∃ W, Across S M s x y W (L t) (H t)) :
    Sparse univ F q (sideCost n₀ m₀ d m J) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun _ _ g => used ⟨_,_,g⟩
  obtain ⟨i,j,f⟩ := used
  obtain ⟨_,early⟩ := pass f 0
  obtain ⟨R,test⟩ := reserve early
  let C := fun (r : Bool) (t : Fin (poles n₀ d m J)) x y =>
    ∃ W, Ready S (R r) s x y W (L t.succ) (H t.succ)
  refine Sparse.steps (m:=panels n₀ d m J) C (Nat.lt_succ_self _) ?_ ?_
  · intro x y g t
    obtain ⟨W,p⟩ := pass g t.succ
    obtain ⟨r,h⟩ := test p (ord (Fin.succ_pos t))
    exact ⟨r,W,h⟩
  · intro a t
    exact finish (J:=J) (G:=R a) (s:=s) (L:=fun i => L (t i).succ) (H:=fun i => H (t i).succ)
      supply ⟨roles.diff,fun _ _ g => roles.color g.1⟩ codes size cap (Nat.le_succ _)
      (fun _ _ lt => ord (Fin.succ_lt_succ_iff.mpr (t.strictMono lt))) (fun _ _ g => g.2)

end Flow.Single

end
end Voronoi.Exposure
