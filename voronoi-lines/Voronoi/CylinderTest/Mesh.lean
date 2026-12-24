import Voronoi.CylinderTest.Frame

/-!
# Choosing a common frame on enough steps
-/

namespace Voronoi.CylinderTest

open Finset Exponent Exponent.Nearest Departure Reach Cylinder
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {C : Gauge}
variable {n m q l D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {r S A B ε θ : ℝ} {X Y O Q N T : R3}

def windows (P : Net C) (D : ℕ) := P.m * rows D + 1
def cost (P : Net C) (D : ℕ) := P.m ^ (windows P D) * 12

theorem count (A : Net C) (hn : windows A D = n)
    (I : Bands C l₀ z₀) (ang : Axial.Directions V L)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (g : Fin A.m → Frame R3)
    (obs : ∀ e ∈ E, ∃ w : Fin n → Fin A.m, Coded D V L O (g ∘ w) S e.1 e.2 C.ε l₀ z₀) :
    E.card ≤ cost A D * V.card := by
  let W (w : Fin n → Fin A.m) :=
    E.filter (fun e => Coded D V L O (g ∘ w) S e.1 e.2 C.ε l₀ z₀)
  have cov : E ⊆ univ.biUnion W := by
    intro e h
    obtain ⟨w,p⟩ := obs e h
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_filter.mpr ⟨h,p⟩⟩
  have bound (w) : (W w).card ≤ 12 * V.card := by
    have many : Fintype.card (Fin A.m) * rows D < n := by
      rw [Fintype.card_fin,← hn,windows]
      exact Nat.lt_succ_self _
    obtain ⟨c,t,col⟩ := Exponent.Count.repeated w many
    have sub : W w ⊆ E := filter_subset _ _
    apply framed (f:=g c) (O:=O) (S:=S) I ang (sub.trans ends) (fun _ m => diff _ (sub m)) t
    intro e h
    exact (mem_filter.mp h).2.take t fun k => congrArg g (col k)
  apply (card_le_card cov).trans
  refine (Storage.union_card_le univ W (fun w _ => bound w)).trans ?_
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,cost,hn,mul_assoc,le_refl]

end
end Voronoi.CylinderTest
