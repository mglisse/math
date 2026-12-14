import Voronoi.Exponent.SweepCodes

/-!
# Applying the variable-width grouping before a spatial stage

Inside a single color class the extra condition about colors in
(23) is automatic. In this file the width and location of each
record may depend on the entire sample.
-/

namespace Voronoi.Exponent

open Finset Count Budget
open scoped Classical

variable {E F ι β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m q b l : ℕ} {K : ℝ}

namespace Grouping

variable [MetricSpace F] {M : Finset ι} {x : ι → F} {a : ι → ℝ}
variable {g : ι → ι} {c : ι → β}

abbrev Class (M : Finset ι) (x : ι → F) (a : ι → ℝ) (g : ι → ι) :=
  Groups M x a g (fun _ => ())

theorem Groups.restrict (G : Groups M x a g c) (i : ι) :
    Class (M.filter fun j => c j = c i) x a g := by
  constructor
  · intro j hj
    obtain ⟨h,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨G.mem _ h,(G.same j h).trans e⟩
  · exact fun _ hj => G.fixed _ (mem_filter.mp hj).1
  · exact fun _ _ => rfl
  · exact fun _ hj => G.minimal _ (mem_filter.mp hj).1
  · exact fun _ hj => G.close _ (mem_filter.mp hj).1
  · intro j hj k hk _
    obtain ⟨a,h⟩ := mem_filter.mp hj
    obtain ⟨b,e⟩ := mem_filter.mp hk
    exact G.apart _ a _ b (h.trans e.symm)

end Grouping

namespace Nearest.Solved

variable {P Q : Sample E → Prop} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

/-- Choose the location of each record once, and reuse it for
every member of its color class. -/
theorem group_with (plan : ∀ S, P S →
    ∃ (x : Finset S.label → F) (a : Finset S.label → ℝ),
      (∀ i ∈ S.M, 0 < a i) ∧
      ∀ (c : Finset S.label → ℕ × ℕ) i, i ∈ S.M →
      ∀ g, Grouping.Class (S.piece c i).M x a g → Q (S.piece c i))
    (next : Solved Q q) : Solved P q := by
  obtain ⟨D,pack⟩ := Spatial.packing F 4000
  refine next.partition (D*2+1) ?_
  intro S s
  obtain ⟨x,a,pos,good⟩ := plan S s
  obtain ⟨g,c,G,bound⟩ := Grouping.grouping S.M x pos pack
  refine ⟨ℕ × ℕ,c,?_,fun i hi => represents (good c i hi g (G.restrict i))⟩
  convert bound.trans (Budget.groups_cost S.size _) using 1
  congr 2
  exact Subsingleton.elim _ _

end Nearest.Solved
end Voronoi.Exponent
