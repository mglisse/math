import Voronoi.Endpoint.Straddle

/-!
# Naming a path by the two chains at its last split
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


structure Route (F : Plot (Fork g A)) where
  last : Fork g A → Fork g A
  mem : ∀ {u}, u ∈ F.nodes → last u ∈ F.nodes
  below : ∀ {u}, u ∈ F.nodes → last u ≤ u
  root : ∀ {u}, u ∈ F.nodes → F.top (last u) = F.top u
  const : ∀ {u v}, F.top u = F.top v → last u = last v

theorem route (p : F.Paths) : Nonempty (Route F) := by
  obtain ⟨f,h⟩ := F.deepest level
  refine ⟨fun u => f (F.top u),fun m => (h _ m).1,?_,fun m => (h _ m).2.1,fun e => congrArg f e⟩
  intro u m
  obtain ⟨a,t,l⟩ := h u m
  rcases p _ a _ m t with r|r
  · exact r
  · exact ascend le_rfl r l

namespace Route

variable (R : Route F) (P : α → Finset ι)

def dest (v : Fork g A) := (R.last v).pair P

def prior := F.nodes.filter fun v => v.pair P ≠ R.dest P v

theorem before : u ∈ R.prior P ↔ u ∈ F.nodes ∧ u.pair P ≠ R.dest P u := mem_filter

theorem few : ((R.prior P).image (R.dest P)).card ≤ F.roots.card := by
  have sub : (R.prior P).image (R.dest P) ⊆ F.roots.image (R.dest P) := by
    intro z h
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    have q := ((R.before P).mp m).1
    exact mem_image.mpr ⟨F.top v,mem_image_of_mem _ q,congrArg (pair P) (R.const (Plot.fixed q))⟩
  exact (card_le_card sub).trans card_image_le

theorem cover : (F.nodes.image (pair P)).card ≤
    F.roots.card + ((R.prior P).image (pair P)).card := by
  let V := (R.prior P).image (pair P)
  have sub : F.nodes.image (pair P) ⊆ F.roots.image (R.dest P) ∪ V := by
    intro z h
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    by_cases q : v.pair P = R.dest P v
    · exact mem_union_left _ (mem_image.mpr ⟨F.top v,mem_image_of_mem _ m,
        (congrArg (pair P) (R.const (Plot.fixed m))).trans q.symm⟩)
    exact mem_union_right _ (mem_image_of_mem _ ((R.before P).mpr ⟨m,q⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))

variable [Nonempty ι] {P : α → Finset ι}

theorem seen (q : g.Due A P) (m : u ∈ F.nodes) : u.Sees (R.dest P u) :=
  (own_pair q _).higher (R.below m)

omit [Nonempty ι] in
theorem one (q : g.Due A P) (m : u ∈ R.prior P) (n : v ∈ R.prior P)
    (e : R.dest P u = R.dest P v) (l : R.last u ≤ R.last v) :
    F.top u = F.top v := by
  obtain ⟨a,b⟩ := (R.before P).mp m
  have c := ((R.before P).mp n).1
  rcases IsWood.compare l (R.below a) with h|h
  · exact (R.root a).symm.trans
      (((F.segment (R.mem a) l (h.trans (F.up a) |>.trans_eq (R.root a).symm)).2).symm.trans
        (R.root c))
  · apply (b (side_ext ?_)).elim
    intro i
    rw [pair_side,dest,pair_side]
    symm
    apply (identity q (R.below a) i).mpr
    have y : (R.last u).name P i = (R.last v).name P i := by
      rw [← pair_side,← pair_side]
      exact congrArg (side i) e
    have d := (identity q l i).mp y
    exact le_antisymm (ordered P i (R.below a)) ((ordered P i h).trans_eq d.symm)

end Route

end Fork

end
end Voronoi.Endpoint
