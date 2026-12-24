import Voronoi.Cylinder.Frame

/-!
# A linear bound in every collection of azimuths
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open Nearest Height
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} 
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

def windows (A : Net C) := A.m * frameSteps + 1
def cost (A : Net C) := A.m ^ (windows A) * 12

theorem count (A : Net C) (hn : windows A = n)
    (unit : ‖N‖ = 1) (I : Bands C l₀ z₀) (D : Axial.Directions V L)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, Step V L O N S e.1 e.2 C.ε (l₀ k) (z₀ k)) :
    E.card ≤ cost A * V.card := by
  obtain ⟨g,good⟩ := A.axes N unit
  let W (w : Fin n → Fin A.m) :=
    E.filter (fun e => ∀ k, Code V L O (g (w k)) S e.1 e.2 C.ε (l₀ k) (z₀ k))
  have cov : E ⊆ univ.biUnion W := by
    intro e h
    choose X Q U using obs e h
    let T := fun k => Polar.ray N (X k-Q k)
    refine mem_biUnion.mpr ⟨A.code ∘ T,mem_univ _,mem_filter.mpr ⟨h,?_⟩⟩
    intro k
    obtain ⟨a,b⟩ := good (T k) (U k).1.spot.read.unit (Polar.perpendicular unit _)
    refine ⟨X k,Q k,?_⟩
    rw [Function.comp_apply,a]
    exact ⟨(U k).1,(U k).2,b⟩
  have bound (w) : (W w).card ≤ 12 * V.card := by
    have many : Fintype.card (Fin A.m) * frameSteps < n := by
      rw [Fintype.card_fin,← hn,windows]
      exact Nat.lt_succ_self _
    obtain ⟨c,t,col⟩ := Exponent.Count.repeated w many
    have sub : W w ⊆ E := filter_subset _ _
    apply framed (f:=g c) (O:=O) (S:=S) I D (sub.trans ends) (fun _ m => diff _ (sub m)) t
    intro e h k
    rw [← col k]
    exact (mem_filter.mp h).2 (t k)
  apply (card_le_card cov).trans
  refine (Storage.union_card_le univ W (fun w _ => bound w)).trans ?_
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,cost,hn,mul_assoc,le_refl]

end
end Voronoi.Cylinder
