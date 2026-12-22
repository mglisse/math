import Voronoi.Endpoint.Bins

/-!
# The least event cell on a chain of equal binary ranks
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

abbrev Tag (α ι : Type) := α × Finset ι

def tier {ι : Type} (V : Finset ι) := Nat.log 2 V.card

omit [LinearOrder ι] in
theorem tier_mono {U V : Finset ι} (h : U ⊆ V) : tier U ≤ tier V :=
  Nat.log_mono_right (card_le_card h)

theorem overlap {U V Z : Finset ι} (m : U.Nonempty) (n : V.Nonempty)
    (a : U ⊆ Z) (b : V ⊆ Z) (p : tier U = tier Z) (q : tier V = tier Z) :
    (U ∩ V).Nonempty := by
  by_contra x
  have d : Disjoint U V := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp x)
  have l := card_le_card (union_subset a b)
  rw [card_union_of_disjoint d] at l
  have lo : 2^tier Z ≤ U.card := by rw [← p]; exact Nat.pow_log_le_self _ (card_pos.mpr m).ne'
  have hi : 2^tier Z ≤ V.card := by rw [← q]; exact Nat.pow_log_le_self _ (card_pos.mpr n).ne'
  have z : Z.card < 2^(tier Z+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at z
  omega

namespace Grid

variable (g : Grid p) (P : α → Finset ι) {U V Z : Finset ι}

def Last (x : α) (U : Finset ι) := U ∈ g.family P x ∧
  ∀ V ∈ g.family P x, V ⊆ U → tier V = tier U → V = U

theorem last_cell (h : V ∈ g.family P x) :
    ∃ U, g.Last P x U ∧ U ⊆ V ∧ tier U = tier V := by
  let T := (g.family P x).filter (fun U => U ⊆ V ∧ tier U = tier V)
  obtain ⟨U,m⟩ := Finset.exists_minimal (s := T) ⟨V,mem_filter.mpr ⟨h,Subset.rfl,rfl⟩⟩
  obtain ⟨a,l,t⟩ := mem_filter.mp m.1
  refine ⟨U,⟨a,fun Z b c d => ?_⟩,l,t⟩
  exact Finset.Subset.antisymm c (m.2 (mem_filter.mpr ⟨b,c.trans l,d.trans t⟩) c)

def core (x : α) (V : Finset ι) :=
  if h : V ∈ g.family P x then (g.last_cell P h).choose else ∅

theorem core_spec (m : V ∈ g.family P x) :
    g.Last P x (g.core P x V) ∧ g.core P x V ⊆ V ∧ tier (g.core P x V) = tier V := by
  rw [core,dif_pos m]
  exact (g.last_cell P m).choose_spec

theorem unique (h : g.Last P x U) (l : g.Last P x V) (q : tier U = tier V)
    (m : (U ∩ V).Nonempty) : U = V := by
  rcases g.laminar P h.1 l.1 m with a|a
  · exact l.2 _ h.1 a q
  · exact (h.2 _ l.1 a q.symm).symm

theorem core_eq (m : U ∈ g.family P x) (n : V ∈ g.family P x)
    (s : U ⊆ V) (q : tier U = tier V) : g.core P x U = g.core P x V := by
  obtain ⟨a,b,c⟩ := g.core_spec P m
  obtain ⟨d,e,f⟩ := g.core_spec P n
  exact g.unique P a d ((c.trans q).trans f.symm)
    (overlap ((g.family_iff P).mp a.1).1 ((g.family_iff P).mp d.1).1
      (b.trans s) e (c.trans q) f)

def rank (x : α) (t : ℕ) (i : ι) := tier (g.bin P x t i)

theorem rank_mono (x : α) (i : ι) (h : s ≤ t) : g.rank P x s i ≤ g.rank P x t i :=
  tier_mono (g.grow_bin P x i h)

def tag (x : α) (t : ℕ) (i : ι) : Tag α ι := (x,g.core P x (g.bin P x t i))

end Grid

end
end Voronoi.Endpoint
