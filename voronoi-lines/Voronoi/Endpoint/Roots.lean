import Voronoi.Endpoint.Leaves

/-!
# One initial root per pair and the levels seen by a path
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Fork

variable {u v w z : Fork g A}

variable [Fintype α] [Fintype ι]

theorem whole (g : Grid p) (A : α × α → Finset ι) {T : Finset (α × α)}
    (sub : ∀ e, (A e).Nonempty → e ∈ T) :
    ∃ F : Plot (Fork g A), F.nodes = univ ∧ F.roots.card ≤ T.card := by
  choose top up h using fun u : Fork g A => exists_le_maximal univ (mem_univ u)
  have last (u v : Fork g A) (e : u.edge = v.edge) : top u = top v := by
    obtain ⟨w,a,b⟩ := common (((same_edge (up u)).symm.trans e).trans (same_edge (up v)))
    exact ((h u).eq_of_le (mem_univ _) a).trans ((h v).eq_of_le (mem_univ _) b).symm
  let F : Plot (Fork g A) :=
    ⟨univ,top,fun _ => up _,fun _ l _ => ⟨mem_univ _,(last _ _ (same_edge l)).symm⟩⟩
  refine ⟨F,rfl,card_le_card_of_injOn edge (fun v _ => sub _ ⟨_,v.chosen⟩) ?_⟩
  intro u m v n e
  exact (Plot.mem_roots.mp m).2.symm.trans ((last _ _ e).trans (Plot.mem_roots.mp n).2)

omit [Fintype α] [Fintype ι]

theorem below_place (u v w : Fork g A) (t : ℕ) (l : u ≤ v) (r : t ≤ v.level)
    (s : w.level ≤ t) (e : place t u = place t w) : w ≤ v :=
  ⟨s.trans r,(higher r e.symm).trans l.2⟩

theorem level_mono : Monotone (level : Fork g A → ℕ) := fun _ _ h => h.1

theorem higher_place (a : u ≤ v) (l : v.level ≤ t) : place t u = place t v := higher l a.2

theorem in_cell (h : u ≤ v) (a : Bool) (l : v.level ≤ t) :
    g.center (side a v.edge) t u.key = g.center (side a v.edge) t v.key :=
  g.coarser l (up h a)

end Fork

end
end Voronoi.Endpoint
