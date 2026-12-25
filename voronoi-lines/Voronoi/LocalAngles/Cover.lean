import Voronoi.LocalAngles.Class

/-!
# Restoring all the choices of signs
-/

namespace Voronoi.LocalAngles

open Finset Exponent Exponent.Count Nearest Synchrony Exposure Sectors WalkSteps Log.Cut.Overlap ColumnChoices Towers
open scoped Classical
noncomputable section

variable {c ε η J s : ℝ} {d k l m n q r : ℕ} {S : Sample R3 (some d)}
variable {G : S.label → S.label → Prop} {w : Finset S.label → ℝ} {Y : Layout S}
variable {X : LocalSteps S c ε η J s w G n} {L : S.label → Site R3}
variable {E W F B : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r' b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

def bill (k r : ℕ) := 2*ColumnChoices.cost k r + 2*ColumnChoices.cost k r

theorem cover {a : Letter} {t₀ : Fin (2*k+1) → Fin n} (q : ℕ)
    (ready : LocalFrames.Ready Y c (k+1)) (roles : RoleGraph S G r' b)
    (low : ∀ ⦃x y⦄, G x y → ‖(Y.1 x).p‖ ≤ ‖(Y.1 y).p‖)
    (many : 2*Fintype.card S.label ≤ tower r)
    (space : Spaced t₀ (span (11*r+1))) :
    Sparse univ (bits X Y.1 a t₀) q (bill k r) := by
  let E := univ.filter (fun e : S.label × S.label => bits X Y.1 a t₀ e.1 e.2)
  have bound : Log.Charged E Prod.fst Prod.snd (2*ColumnChoices.cost k r) :=
    peel (fun _ s => thin ready roles low many (a:=a) (X:=X)
      (fun _ m => (mem_filter.mp (s m)).2) space)
  refine bound.sparse (side:=fun i => S.color i = r') ?_ ?_
  · intro x y g
    exact ⟨(roles.color g.1).1,fun v => roles.diff (v.symm.trans (roles.color g.1).2)⟩
  exact fun x y g => ⟨(x,y),mem_filter.mpr ⟨mem_univ _,g⟩,rfl,rfl⟩

def steps (k : ℕ) := 8*(2*k)+1
def price (k r : ℕ) := 8^steps k*bill k r

theorem all_signs (X : LocalSteps S c ε η J s w G n) (q : ℕ)
    (ready : LocalFrames.Ready Y c (k+1)) (roles : RoleGraph S G r' b)
    (low : ∀ ⦃x y⦄, G x y → ‖(Y.1 x).p‖ ≤ ‖(Y.1 y).p‖)
    (many : 2*Fintype.card S.label ≤ tower r)
    (size : steps k*(span (11*r+1)+1) ≤ n) :
    Sparse univ G q (price k r) := by
  let t := WalkSteps.index _ size
  have count : Fintype.card Letter = 8 := by simp [Letter]
  unfold price
  rw [← count]
  refine Sparse.steps (fun a i x y => key X Y.1 (t i) (x,y) = a) (m:=2*k)
    (by rw [count]; exact Nat.lt_succ_self _) (fun _ _ _ _ => ⟨_,rfl⟩) ?_
  intro a u
  exact cover (a:=a) (X:=X) q ready roles low many ((spaced _ size).sub u)

end
end Voronoi.LocalAngles
