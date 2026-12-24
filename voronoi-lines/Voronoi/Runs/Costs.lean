import Voronoi.Repetition.Count

/-!
# Using many names for an edge while paying for events at its original labels
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : β × β → Finset ι} {E F : Finset (β × β)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ} {f : β → α}

/-- A name is a pair of copies. Every name in F is counted with its own
multiplicity. Events and vertex weights live on the original labels. -/
def Cost (f : β → α) (F : Finset (β × β)) (D : ℕ) :=
  ∀ rate : α → ℕ, ∑ e ∈ F, min (rate (f e.1)) (rate (f e.2)) ≤ D * ∑ x, rate x

def Test (f : β → α) (E : Finset (β × β)) (A : β × β → Finset ι) (b D : ℕ) :=
  ∀ F ⊆ E, Many F A b → Cost f F D

/-- This is the only use of the graph test in the proof. -/
theorem common_limit {u : Fin b → ℕ} (lim : Test f E A b D)
    (s : F ⊆ E) (p : ∀ e ∈ F, Accept (history T (A e) 1 v) u) :
    Cost f F (2^b*D) := by
  intro rate
  let G := fun a => F.filter (fun e => Side T (A e) v u a)
  have pay : ∀ a, ∑ e ∈ G a, min (rate (f e.1)) (rate (f e.2)) ≤ D * ∑ x, rate x := by
    intro a
    exact lim (G a) ((filter_subset _ _).trans s)
      (side_rows (a:=a) (u:=u) (T:=T) (v:=v) (fun _ m => (mem_filter.mp m).2)) rate
  calc
    _ ≤ ∑ e ∈ F, ∑ a : Fin b → Bool,
        if Side T (A e) v u a then min (rate (f e.1)) (rate (f e.2)) else 0 := by
      refine sum_le_sum fun e m => ?_
      obtain ⟨a,r⟩ := sides (p e m)
      exact le_trans (le_of_eq (if_pos r).symm) (single_le_sum
        (f:=fun a => if Side T (A e) v u a then min (rate (f e.1)) (rate (f e.2)) else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ a))
    _ = ∑ a, ∑ e ∈ G a, min (rate (f e.1)) (rate (f e.2)) := by
      rw [sum_comm]
      simp only [G,sum_filter]
    _ ≤ ∑ _a : Fin b → Bool, D * ∑ x, rate x := sum_le_sum (fun a _ => pay a)
    _ = _ := by simp [mul_assoc]

end
end Voronoi.Runs
