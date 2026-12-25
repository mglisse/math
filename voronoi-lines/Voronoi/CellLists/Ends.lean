import Voronoi.CellLists.Calendar

/-!
# Trimming intervals to the first and last request with a common name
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

variable [Fintype α] [LinearOrder τ]

theorem ends (p : Pays I e x (units I e k) C D) (runs : RunsOf I x e k) :
    Nonempty (Ends I x e k (CellLists.toll C*units I e k) (CellLists.load D)) := by
  obtain ⟨R,size,lim,cov⟩ := calendar p
  obtain ⟨d,t,w⟩ := assign cov
  obtain ⟨u⟩ := cut runs d w lim
  apply u.larger _ le_rfl
  unfold CellLists.toll
  rw [mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right size _)

end
end Voronoi.CellLists
