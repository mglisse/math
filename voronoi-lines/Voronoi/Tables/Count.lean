import Voronoi.Tables.Shared

/-!
# The residual family on the short-pair records
-/

namespace Voronoi.Tables

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}

variable {g : ℕ → ℕ} {Y : R3} {L : ℕ}

def Tight (S : Sample R3 χ) (A : Finset ↥S.M) (b : ↥S.M → ℕ)
    (x y : ↥S.M → S.label) (s : ↥S.M → Node f) :=
  ∀ i ∈ A, ∀ j ∈ A, record x y s i = record x y s j → CloseAt S b x y i j

theorem Tight.few (p : Tight S A b x y s) (k : Returns S A b x y L) :
    Few A b (record x y s) L := by
  intro e
  have same : Portions.places A b (record x y s) e =
      (A.filter fun i => record x y s i = e).image b := by
    ext w
    simp [placed_iff,and_assoc]
  rw [same]
  apply k _ (filter_subset _ _)
  intro i hi j hj
  obtain ⟨a,l⟩ := mem_filter.mp hi
  obtain ⟨u,t⟩ := mem_filter.mp hj
  exact p _ a _ u (l.trans t.symm)

def cost (n D m h K G : ℕ) := Scopes.toll (n*12) D 3 m h K (Orders.density G)

theorem small {u : ℕ → ℕ} (a : Repetition.Small u) (d : Slow g) (n D m : ℕ) :
    Repetition.Small (fun h => cost n D m h (u h) (g h)) :=
  Portions.small _ _ a (Repetition.Small.costs d.density)

namespace Ledger
variable (p : Ledger S a t A n b x y z s u v U)
variable (single : One A b x y z K) (pack : Spatial.Packing R3 3 D)
variable (t₀ : Rungs.Test (χ:=χ) m g) (cap : Travel.Cap S Y)
include p single pack t₀ cap

theorem reduce :
    ∃ B ⊆ A, Tight S B b x y s ∧
      A.card ≤ U.card * cost n D m (levels S.n) K (g (levels S.n)) + B.card := by
  obtain ⟨R,w,r⟩ := anchor p.first p.location
  let B := A.filter fun i => ¬ Far S b R i
  let C := A.filter (Far S b R)
  have d : C ⊆ A := filter_subset _ _
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · intro i hi j hj e
    exact close_at p.first r w (mem_filter.mp hi).1 (mem_filter.mp hj).1 e (mem_filter.mp hi).2
  have a := (p.sub d).far_bound (single.sub d) pack t₀ cap
    (R:=R) (fun _ a _ b => w _ (d a) _ (d b)) (fun _ e => r _ (d e))
    (fun _ e => (mem_filter.mp e).2)
  exact (card_filter_add_card_filter_not (s:=A) (Far S b R)).symm.le.trans (Nat.add_le_add_right a _)

theorem count (k : Returns S A b x y L) :
    A.card ≤ U.card * (cost n D m (levels S.n) K (g (levels S.n)) + (L+6)*K) := by
  obtain ⟨_,d,t,h⟩ := p.reduce single pack t₀ cap
  rw [mul_add]
  exact h.trans (Nat.add_le_add_left ((p.sub d).by_index (single.sub d)
    (t.few (L:=L) fun _ e => k _ (e.trans d))) _)

end Ledger

end
end Voronoi.Tables
