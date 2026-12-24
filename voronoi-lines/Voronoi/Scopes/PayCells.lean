import Voronoi.Scopes.Packing

/-!
# Addresses attached to the records of the short pairs
-/

namespace Voronoi.Scopes

open Finset Exponent Exponent.Nearest Precision
open scoped Classical
noncomputable section

variable {ι : Type} {m n K : ℕ} {x y : ℝ} {a b : ℤ}
open Exponent.Spatial Anchors
variable {E : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {X : ι → E} {ρ R : ι → ℝ} {i j : ι} {A : Finset ι} {D : ℕ}
open Portions
variable [Fintype ι] {κ α : Type} [Fintype α]
variable {s l r : ι → κ} {u : ι → ℕ} {P : κ → α × α}
variable {U : Finset κ} {x y z : ι → α} {M L B h J : ℕ}

structure Address (A : Finset ι) (s : ι → κ) (f : Grid S)
    (X : ι → E) (ρ R : ι → ℝ) : Prop where
  inside : ∀ i ∈ A, X i ∈ S
  high : ∀ i ∈ A, f.scale 0 ≤ ρ i
  pos : ∀ i ∈ A, 0 < R i
  same : ∀ i ∈ A, ∀ j ∈ A, s i = s j → X i = X j ∧ ρ i = ρ j ∧ R i = R j

def Localized (A : Finset ι) (u : ι → ℕ) (l : ι → κ)
    (K : ℕ) (X : ι → E) (ρ R : ι → ℝ) :=
  ∀ i ∈ A, ∀ j ∈ A, l i = l j → u i = u j → Together K (u i) X ρ R i j

def send (f : Grid S) (K : ℕ) (X : ι → E) (ρ R : ι → ℝ) (u : ι → ℕ) :=
  locate (cell f K X ρ R) u

theorem Address.few (g : Address A s f X ρ R) (pack : Packing E 3 D)
    (h : Few A u l M) (d : Localized A u l K X ρ R) :
    Few A (send f K X ρ R u) l (M*price K D) := by
  refine (nested _ _ _ _ _).few h ?_
  intro k t
  let V := (A.filter fun i => l i = k).filter fun i => u i = t
  have sub : V ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  refine price_cell f pack (fun i a => g.inside i (sub a))
    (fun i a => (f.pos 0).trans_le (g.high i (sub a))) (fun i a => g.pos i (sub a)) ?_
  intro i a j b
  obtain ⟨e,q⟩ := mem_filter.mp a
  obtain ⟨v,w⟩ := mem_filter.mp b
  exact q ▸ d i (sub a) j (sub b) ((mem_filter.mp e).2.trans (mem_filter.mp v).2.symm)
    (q.trans w.symm)

theorem Address.chain (g : Address A s f X ρ R) (K : ℕ) (u : ι → ℕ) :
    Chain A (send f K X ρ R u) s := by
  apply (nested _ _ _ _ _).chain
  intro i a j b e m
  obtain ⟨l,h,d⟩ := g.same i a j b e
  rw [cell,cell,l,h,d]

def toll (K D M B h J L : ℕ) := Portions.toll B h J L (M*price K D)

theorem count (pack : Packing E 3 D) (size₀ : Fintype.card ι ≤ 2^h)
    (g : Address A s f X ρ R) (small : Records A U P x y s)
    (left : Records A U P x z l) (right : Records A U P y z r)
    (lc : Few A u l M) (rc : Few A u r M)
    (cl : Localized A u l K X ρ R) (cr : Localized A u r K X ρ R)
    (test : Heavy.Test (read A (send f K X ρ R u) (edge x y)) B L)
    (local₀ : Local A (send f K X ρ R u) x y z J) :
    A.card ≤ U.card * toll K D M B h J L :=
  Portions.count ((nested _ _ _ _ _).forest _) ((size _ _).trans size₀)
    small (g.chain _ _) left right (g.few pack lc cl) (g.few pack rc cr) test local₀

end
end Voronoi.Scopes
