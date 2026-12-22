import Voronoi.Endpoint.Packing

/-!
# Charging each occurrence after the first to one child of a split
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

def childrenAt (v : Fork g A) :=
  (A v.edge).filter fun i =>
    g.duo v.edge v.level i = g.duo v.edge v.level v.key ∧
    ∀ j ∈ A v.edge, g.duo v.edge (v.level-1) i = g.duo v.edge (v.level-1) j → i ≤ j

theorem child : i ∈ v.childrenAt ↔ i ∈ A v.edge ∧
    g.duo v.edge v.level i = g.duo v.edge v.level v.key ∧
    ∀ j ∈ A v.edge, g.duo v.edge (v.level-1) i = g.duo v.edge (v.level-1) j → i ≤ j :=
  mem_filter

theorem charged (g : Grid p) (m : i ∈ A e) (l : j ∈ A e) (d : j < i) :
    ∃ v : Fork g A, v.edge = e ∧ i ∈ v.childrenAt := by
  let T := (A e).filter (· < i)
  obtain ⟨z,h,b⟩ := exists_min_image T (g.joint e i) ⟨j,mem_filter.mpr ⟨l,d⟩⟩
  obtain ⟨mz,a⟩ := mem_filter.mp h
  have pos := g.joint_pos a.ne' e
  obtain ⟨v,p,t,w,_⟩ := merge m mz rfl pos
  refine ⟨v,p,?_⟩
  rw [childrenAt,p,t]
  refine mem_filter.mpr ⟨m,w,?_⟩
  intro u mu g1
  by_contra! r
  have := b u (mem_filter.mpr ⟨mu,r⟩)
  have := g.joint_le.mpr g1
  omega

variable [Fintype ι]

theorem children_count (pos : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (v : Fork g A) : v.childrenAt.card ≤ (D*2)^2 := by
  refine le_trans ?_ (g.box_card pack v.edge v.key v.level)
  refine card_le_card_of_injOn (g.duo v.edge (v.level-1))
    (fun _ m => g.subbox pos v.pos (child.mp m).2.1) ?_
  intro i mi j mj h
  obtain ⟨a,_,s⟩ := child.mp mi
  obtain ⟨b,_,t⟩ := child.mp mj
  exact le_antisymm (s j b h) (t i a h.symm)

variable [Fintype α]

theorem per_edge (g : Grid p) (pos : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (A : α × α → Finset ι) (e : α × α) :
    (A e).card ≤ 1 + (univ.filter fun v : Fork g A => v.edge = e).card * (D*2)^2 := by
  rcases (A e).eq_empty_or_nonempty with h|h
  · simp [h]
  let S := univ.filter fun v : Fork g A => v.edge = e
  have sub : A e ⊆ {(A e).min' h} ∪ S.biUnion childrenAt := by
    intro i m
    rcases (min'_le _ i m).eq_or_lt with r|r
    · exact mem_union_left _ (mem_singleton.mpr r.symm)
    obtain ⟨v,x,y⟩ := charged g m (min'_mem _ h) r
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,x⟩,y⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (card_singleton _).le
    (Exponent.Storage.union_card_le _ _ fun v _ => children_count pos pack v)))

theorem leaves (g : Grid p) (pos : 1 ≤ K) (pack : Packing E (8*K+2) D)
    {T : Finset (α × α)} (sub : ∀ e, (A e).Nonempty → e ∈ T) :
    mass univ A ≤ T.card + Fintype.card (Fork g A) * (D*2)^2 := by
  unfold mass
  rw [← sum_subset (subset_univ T) (by
    intro e _ n
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (sub e) n)))]
  refine (sum_le_sum (fun e _ => per_edge g pos pack A e)).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← sum_mul,
    sum_card_fiberwise_eq_card_filter _ _ edge]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ _)) _

end Fork

end
end Voronoi.Endpoint
