import Voronoi.GuardGrid.Setup

/-!
# Representatives and crossing edges of components
-/

namespace Voronoi.GuardGrid

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {P : ι → E} {d : ι → ℝ} {β : ι → ℤ} {G : ι → E → Prop} {α K s : ℝ}
variable {i j l u v : ι} {x y z : E} {t a D b n r : ℕ}

variable {L : ι → ι → Prop} {g : ι → ι}

/-- The representatives we need for a symmetric graph. A component
meeting both sides of any cut has an edge crossing that cut. -/
structure Groups (M : Finset ι) (L : ι → ι → Prop) (g : ι → ι) : Prop where
  mem : ∀ i ∈ M, g i ∈ M
  same : ∀ i ∈ M, ∀ j ∈ M, L i j → g i = g j
  crosses : ∀ i ∈ M, ∀ W : ι → Prop, ¬(W i ↔ W (g i)) →
    ∃ u ∈ M, ∃ v ∈ M, L u v ∧ W u ∧ ¬W v ∧ g u = g i
  respects : ∀ i ∈ M, ∀ W : ι → Prop, (∀ u ∈ M, ∀ v ∈ M, L u v → (W u ↔ W v)) →
    (W i ↔ W (g i))

omit [MetricSpace E] in
theorem groups (M : Finset ι) (sym : ∀ i j, L i j → L j i) :
    ∃ g, Groups M L g := by
  let C := fun i j => ∀ W : ι → Prop, (∀ u ∈ M, ∀ v ∈ M, L u v → (W u ↔ W v)) → (W i ↔ W j)
  let T (i : ι) := M.filter (C i)
  let g (i : ι) := if h : (T i).Nonempty then h.choose else i
  have rep (i) (m : i ∈ M) : (T i).Nonempty := ⟨i,mem_filter.mpr ⟨m,fun _ _ => Iff.rfl⟩⟩
  have chosen (i) (m : i ∈ M) : g i ∈ M ∧ C i (g i) := by
    unfold g
    rw [dif_pos (rep i m)]
    exact mem_filter.mp (rep i m).choose_spec
  have via (i) (m : i ∈ M) (j) (h : j ∈ M) (e : L i j) : g i = g j := by
    have eq : T i = T j := by
      ext k
      simp only [T,mem_filter,C]
      exact ⟨fun ⟨p,a⟩ => ⟨p,fun W q => (q _ m _ h e).symm.trans (a W q)⟩,
        fun ⟨p,a⟩ => ⟨p,fun W q => (q _ m _ h e).trans (a W q)⟩⟩
    unfold g
    rw [dif_pos (rep i m),dif_pos (rep j h)]
    congr 2
  refine ⟨g,fun _ m => (chosen _ m).1,via,?_,fun _ m => (chosen _ m).2⟩
  intro i hi W d
  by_contra! p
  have self : g i = g (g i) := ((chosen _ hi).2 (fun u => g i = g u)
    (fun u m v h e => by dsimp only; rw [via u m v h e])).mp rfl
  have t := (chosen _ hi).2 (fun u => g u = g i ∧ W u) (by
    intro u m v h e
    have a := via _ m _ h e
    dsimp only
    rw [a]
    exact ⟨fun ⟨q,x⟩ => ⟨q,Classical.byContradiction (fun y => p u m v h e x y (a.trans q))⟩,
      fun ⟨q,y⟩ => ⟨q,Classical.byContradiction (fun x => p v h u m (sym _ _ e) y x q)⟩⟩)
  exact d ⟨fun h => (t.mp ⟨rfl,h⟩).2,fun h => (t.mpr ⟨self.symm,h⟩).2⟩

end
end Voronoi.GuardGrid
