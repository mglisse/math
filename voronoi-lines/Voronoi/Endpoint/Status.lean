import Voronoi.Endpoint.Crossings

/-!
# The two thresholds on an event chain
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
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork


def status (P : α → Finset ι) (d : ℕ) (u : Fork g A) :=
  (if u.grade P false < d then 1 else 0 : ℕ) + (if u.grade P true < d then 1 else 0)

def Stable (F : Plot (Fork g A)) (P : α → Finset ι) (d : ℕ) : Prop :=
  ∀ u ∈ F.nodes, ∀ a : Bool, u.grade P a < d → (F.top u).grade P a < d

theorem Stable.sub (h : Stable F P d) (r : G.Refines F) : Stable G P d :=
  fun _ m a l => (ordered P a (r.2 _ m)).trans_lt (h _ (r.1 m) a l)

theorem by_status [Fintype α] [Fintype ι] (br : Plot.Branching (Fork g A) b)
    (base : ∀ G : Plot (Fork g A), G.Refines F → Stable G P d → G.Cost R n) :
    F.Cost (Plot.series b R 2) n := by
  apply Plot.stages br (status P d)
  · intro u _ v l _
    have x := ordered P false l
    have y := ordered P true l
    unfold status
    split_ifs <;> omega
  · intro u _
    have a : u.status P d ≤ 2 := by unfold status; split_ifs <;> omega
    omega
  · intro G r h
    apply base G r
    intro u m a p
    have x := ordered P false (G.up m)
    have y := ordered P true (G.up m)
    have t := h u m
    unfold status at t
    cases a <;> split_ifs at t <;> omega

variable [Nonempty ι]

theorem tracks_grade (s : v.Sees z) (a : Bool) (P : α → Finset ι) :
    g.rank P (side a z).1 v.level (ref (side a z)) = v.grade P a := by
  unfold grade
  rw [s.1,← side_label]
  exact congrArg tier (g.same_bin P (s.2 a).symm)

omit [Nonempty ι] in
theorem same_names (q : g.Due A P) (s : u ≤ v) (f : F.Uniform (grade P a))
    (h : u ∈ F.nodes) (t : v ≤ F.top u) :
    u.name P a = v.name P a := (identity q s a).mpr (f.eq h s t)

end Fork

end
end Voronoi.Endpoint
