import Voronoi.Axial.OneFrame

/-!
# A linear bound with no prescribed direction axis
-/

namespace Voronoi.Axial

open Exponent Exponent.Nearest Exponent.Height
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {N O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {l₁ z₁ : Fin m → ℝ} {S : ι → Site R3} {G : ι → ι → Prop}
variable {p : Parameters}

open Finset Exponent.Count

structure Mesh (p : Parameters) where
  m : ℕ
  code : R3 → Fin m
  axes : ∀ N : R3, ‖N‖ = 1 → ∃ g : Fin m → Frame R3, ∀ T : R3, ‖T‖ = 1 → inner ℝ N T = 0 →
    (g (code T)).N = N ∧ ‖T-(g (code T)).T‖ < p.ε

theorem mesh_exists (p : Parameters) : Nonempty (Mesh p) := by
  obtain ⟨m,c,h⟩ := Polar.frames Frame.euclidean p.pos
  exact ⟨m,c,h⟩

namespace Mesh

def steps (C : Mesh p) := C.m * p.steps + 1
def cost (C : Mesh p) := C.m ^ C.steps * 12

theorem count (C : Mesh p) {l₀ z₀ : Fin C.steps → ℝ}
    (unit : ‖N‖ = 1) (I : Intervals p l₀ z₀) (D : Directions V L)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, InStep V L N e.1 e.2 p.ε (l₀ k) (z₀ k)) :
    E.card ≤ C.cost * V.card := by
  obtain ⟨g,good⟩ := C.axes N unit
  let A (w : Fin C.steps → Fin C.m) :=
    E.filter (fun e => ∀ k, Coded V L (g (w k)) e.1 e.2 p.ε (l₀ k) (z₀ k))
  have cov : E ⊆ univ.biUnion A := by
    intro e h
    choose X Q U using obs e h
    let T := fun k => Polar.ray N (X k-Q k)
    refine mem_biUnion.mpr ⟨C.code ∘ T,mem_univ _,mem_filter.mpr ⟨h,?_⟩⟩
    intro k
    obtain ⟨a,b⟩ := good (T k) (U k).1.read.unit (Polar.perpendicular unit _)
    refine ⟨X k,Q k,?_⟩
    rw [Function.comp_apply,a]
    exact ⟨(U k).1,(U k).2,b⟩
  have bound (w) : (A w).card ≤ 12 * V.card := by
    have many : Fintype.card (Fin C.m) * p.steps < C.steps := by
      rw [Fintype.card_fin,steps]
      exact Nat.lt_succ_self _
    obtain ⟨c,t,same⟩ := repeated w many
    have sub : A w ⊆ E := filter_subset _ _
    apply framed (f:=g c) I D (sub.trans ends) (fun _ m => diff _ (sub m)) t
    intro e h k
    rw [← same k]
    exact (mem_filter.mp h).2 (t k)
  apply (card_le_card cov).trans
  refine (Storage.union_card_le univ A (fun w _ => bound w)).trans ?_
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,cost,mul_assoc,le_refl]

end Mesh

end
end Voronoi.Axial
