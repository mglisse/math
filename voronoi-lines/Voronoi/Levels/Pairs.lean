import Voronoi.Levels.Active
import Voronoi.Levels.Charts

/-!
# Counting section points involving two labels with a common projection
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α]

def Mix (L : α → Site R3) (o x : R3) (i j : α) (t : ℝ) (y : R3) :=
  H o y = t ∧ winners L y ⊆ winners L x ∧ ¬ Common L (winners L y) x ∧
  Coincide L (winners L y) x i j

theorem Mix.at_center (h : Mix L o x i j t y) : Coincide L (winners L x) x i j :=
  ⟨h.2.1 h.2.2.2.left,h.2.1 h.2.2.2.right,h.2.2.2.ne,h.2.2.2.eq⟩

noncomputable def rivals (L : α → Site R3) (x : R3) (i : α) :=
  (winners L x).filter (fun k => (L i).foot x ≠ (L k).foot x)

theorem Mix.boundary (h : Mix L o x i j t y) : Boundary (gap L i) (rivals L x i) y := by
  have a := h.2.2.2.left
  have w := exact_winners L y
  obtain ⟨k,b,d⟩ := other_foot h.2.2.1 i
  exact ⟨fun l _ => sub_nonneg.mpr (w.win a l),
    k,mem_filter.mpr ⟨h.2.1 b,d⟩,sub_eq_zero.mpr (w.tie a b)⟩

theorem Mix.on_side (h : Mix L o x i j t y) : ∃ s, side L x i j s y = 0 :=
  side_of_tie h.2.2.2.eq ((exact_winners _ _).tie h.2.2.2.left h.2.2.2.right)

theorem two_per_side (h : Ready L o x) (lines : Distinct L) (i j : α) (s : Bool) :
    ∀ᶠ W in (𝓝 x).smallSets, ∀ t (A : Finset R3),
      (∀ y ∈ A, y ∈ W ∧ Mix L o x i j t y ∧ side L x i j s y = 0) → A.card ≤ 2 := by
  by_cases c : Coincide L (winners L x) x i j
  · have g (k) (m : k ∈ rivals L x i) :=
      h.plane_box lines (exact_winners L x).tied c
        (mem_filter.mp m).1 (mem_filter.mp m).2 s
    obtain ⟨V,v,r⟩ := boundary_bound (G:=gap L i) g (fun k _ => (gap_grad L x i k).cont)
    filter_upwards [eventually_smallSets_subset.mpr v] with W a t A e
    refine r 0 t A ?_
    intro y m
    obtain ⟨l,u,b⟩ := e y m
    exact ⟨a l,b,u.1,u.boundary⟩
  · apply Eventually.of_forall
    intro W t A e
    have q : ¬ A.Nonempty := by
      rintro ⟨y,m⟩
      exact c (e y m).2.1.at_center
    simp [Finset.not_nonempty_iff_eq_empty.mp q]

def PairCuts (L : α → Site R3) (o x : R3) (W : Set R3) :=
  ∀ i j t (A : Finset R3), (∀ y ∈ A, y ∈ W ∧ Mix L o x i j t y) → A.card ≤ 4

theorem pair_cuts (h : Ready L o x) (lines : Distinct L) :
    ∀ᶠ W in (𝓝 x).smallSets, PairCuts L o x W := by
  unfold PairCuts
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [two_per_side h lines i j false,two_per_side h lines i j true] with W a b t A e
  have g (y) (m : y ∈ A) : side L x i j false y = 0 ∨ side L x i j true y = 0 := by
    obtain ⟨s,r⟩ := (e _ m).2.on_side
    cases s
    · exact .inl r
    · exact .inr r
  exact split_count g
    (fun B sub f => a t B fun y m => ⟨(e y (sub m)).1,(e y (sub m)).2,f y m⟩)
    (fun B sub f => b t B fun y m => ⟨(e y (sub m)).1,(e y (sub m)).2,f y m⟩)

end Voronoi.Levels
