import Voronoi.CellLists.Scan

/-!
# The cell list and the two direction tables
-/

namespace Voronoi.CellLists

open Finset Timeline Tickets Branches Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n C D K L h m N F : ℕ}

variable [Fintype γ] [PartialOrder γ] [Nonempty γ] [Fintype α] [LinearOrder τ]

theorem file (tree : Tree γ F) (ord : Walks w w')
    (low : ∀ i ∈ I, p i ≤ q i) (list₀ : units I e k ≤ K)
    (left : RunsOf I (w ∘ q) e k) (right : RunsOf I (w' ∘ q) e k)
    (l : Ready I (w ∘ p) (w ∘ q) e k C D) (r : Ready I (w' ∘ p) (w' ∘ q) e k C D) :
    Nonempty (Lanes.File I p q e w w' (K * size C F) (CellLists.load D)) := by
  obtain ⟨A,u,s,a,x⟩ := prepare (fun i m => ord.left.mono (low i m)) list₀ left l
  obtain ⟨B,v,t,d,y⟩ := prepare (fun i m => ord.right.mono (low i m)) list₀ right r
  obtain ⟨H,z,g⟩ := Lanes.together tree ord low x y
  exact Lanes.chosen g (z.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add s t)).trans_eq
    (by unfold size; ring))) a d

theorem single (tree : Tree γ F) (ord : Walks w w')
    (low : ∀ i ∈ I, p i ≤ q i) (list₀ : (I.image e).card ≤ K)
    (l : Ready I (w ∘ p) (w ∘ q) e (fun _ => ()) C D)
    (r : Ready I (w' ∘ p) (w' ∘ q) e (fun _ => ()) C D) :
    Nonempty (Lanes.File I p q e w w' (K * size C F) (CellLists.load D)) :=
  file tree ord low ((units_constant I e ()).trans list₀) (single_run ..) (single_run ..) l r

end
end Voronoi.CellLists
