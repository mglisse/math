import Voronoi.Exponent.Records

/-!
# Witnesses at the common list of steps

The only input still required for a spatial or ordered tree is a
sparse covering of the relation defined entirely by witnesses. There
are no tree nodes in the geometric hypothesis.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α β ι E : Type} [DecidableEq α] {V : Finset α} {M : Finset ι}
variable {q h m L B R b : ℕ} {A : α × α → Finset ι}

structure Annuli (b : ℕ) (K : ℝ) where
  core : ℝ
  lo : Fin b → ℝ
  hi : Fin b → ℝ
  core_pos : 0 < core
  lo_pos : ∀ t, 0 < lo t
  valid : ∀ t, lo t ≤ hi t
  near : ∀ t, K*core ≤ lo t
  gaps : ∀ ⦃t u⦄, t < u → K*hi t ≤ lo u

section Spatial

variable [MetricSpace E] {p : Hierarchy ι E B m} {K : ℝ} {f : ι → E}

def Annuli.record (a : Annuli b K) (A : α × α → Finset ι) (f : ι → E) (i : ι)
    (x y : α) : Prop :=
  (∃ j ∈ A (x,y), dist (f j) (f i) ≤ a.core) ∧
  ∀ t, ∃ j ∈ A (x,y), dist (f j) (f i) ∈ Set.Icc (a.lo t) (a.hi t)

theorem spatial_program (v : Spatial.Valid p K R) (pk : 0 < K)
    (adapted : Budget.Adapted p M f h) (active : ∀ e, A e ⊆ M)
    (test : ∀ i ∈ M, ∀ a : Annuli b K, Sparse V (a.record A f i) q L) :
    Nonempty (Program V A p.traces (α → α → Prop) q h (2^h*L) B (R+1) b) := by
  refine records_program (fun e => Spatial.rule v (A e)) adapted.height active ?_
  intro i hi d big T size sub
  let r := fun e => Spatial.rule v (A e)
  let t (j : Fin b) := steps T size j.rev
  have mem (j : Fin b) : t j ∈ T := step_mem _ _ _
  have lt (j : Fin b) : t j < d := mem_range.mp (sub (mem j))
  let lo (j : Fin b) := Spatial.lower p K i (t j)
  let up (j : Fin b) := Spatial.upper p i (t j)
  have hits {x y : α} (g : Records r i d T x y) (j : Fin b) :
      ∃ k ∈ A (x,y), dist (f k) (f i) ∈ Set.Icc (lo j) (up j) := by
    have far : Spatial.Far (occupied p (A (x,y)) (p.node (t j) i)) (p.node (t j+1) i) K :=
      g.2 _ (mem j)
    obtain ⟨z,hz,w⟩ := far
    obtain ⟨⟨k,hk,rfl⟩,atParent⟩ := mem_occupied.mp hz
    refine ⟨k,hk,?_⟩
    rw [← adapted.agrees i hi,← adapted.agrees k (active _ hk)]
    exact ⟨w _ (p.inside _ _).2, Spatial.dist_le atParent (p.inside _ _).2⟩
  by_cases used : ∃ x y, Records r i d T x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,g⟩ := used
  let a : Annuli b K :=
    { core := Spatial.width (p.node d i)
      lo := lo
      hi := up
      core_pos := Spatial.positive big
      lo_pos := fun j => mul_pos pk (Spatial.positive (p.large_before big (lt j)))
      valid := fun j => by
        obtain ⟨_,_,u,w⟩ := hits g j
        exact u.trans w
      near := fun j => mul_le_mul_of_nonneg_left (Spatial.monotone (p.nested (lt j) i)) pk.le
      gaps := fun _ _ e => Spatial.separated p i pk.le
        ((steps T size).strictMono (Fin.rev_lt_rev.mpr e)) }
  refine (test i hi a).mono ?_
  intro u w z
  obtain ⟨j,hj,eq⟩ := z.1
  refine ⟨⟨j,hj,?_⟩,hits z⟩
  rw [← adapted.agrees i hi,← adapted.agrees j (active _ hj)]
  exact Spatial.dist_le (eq.symm ▸ (p.inside d j).2) (p.inside d i).2

end Spatial

section Ordered

variable [LinearOrder β] {p : Hierarchy ι β B m} {f : ι → β}

structure Blocks (β : Type) [LinearOrder β] (b : ℕ) where
  piece : Fin b → Finset β
  apart : ∀ ⦃s t⦄, s < t → Ordered.Before (piece s) (piece t)

def Blocks.record (a : Blocks β b) (A : α × α → Finset ι) (f : ι → β)
    (x y : α) : Prop :=
  ∀ t, ∃ j ∈ A (x,y), f j ∈ a.piece t

theorem ordered_program (v : Ordered.Valid p)
    (adapted : Budget.Adapted p M f h) (active : ∀ e, A e ⊆ M)
    (test : ∀ a : Blocks β b, Sparse V (a.record A f) q L) :
    Nonempty (Program V A p.traces (α → α → Prop) q h (2^h*L) B 2 b) := by
  refine records_program (fun e => Ordered.rule v (A e)) adapted.height active ?_
  intro i _ d _ T size _
  let a : Blocks β b :=
    { piece := fun j => Ordered.block p i (steps T size j)
      apart := fun _ _ e => Ordered.separated p i ((steps T size).strictMono e) }
  refine (test a).mono ?_
  intro x y g t
  obtain ⟨j,hj,w⟩ := g.2 _ (step_mem T size t)
  exact ⟨j,hj,adapted.agrees j (active _ hj) ▸ w⟩

end Ordered

end Voronoi.Exponent.Count
