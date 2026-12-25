import Voronoi.Breadth.Annuli
import Voronoi.LocalTilt.Colors

/-!
# Intervals read on a star of edges
-/

namespace Voronoi.StarAnnuli

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {n m b J D : ℕ} {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a : Bool} {i j : Fin n} {K : ℝ} {w : Fin n → Z → ℝ}

/-- Strict decrease is required only on incident edges. -/
def Falls (V : Bool → Z → β) (E : Finset Z) (w : Fin n → Z → ℝ) :=
  ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z → ∀ i j, i < j → w j z < w i e

def star (V : Bool → Z → β) (E : Finset Z) (e : Z) :=
  E.filter fun z => ∃ a, V a e = V a z

theorem member (t : z ∈ E) (g : V a e = V a z) : z ∈ star V E e :=
  mem_filter.mpr ⟨t,a,g⟩

theorem own (t : e ∈ E) : e ∈ star V E e :=
  member t (a:=false) rfl

def first (p : 4*m ≤ n) (i : Fin m) : Fin n := ⟨4*i.val,by omega⟩
def last (p : 4*m ≤ n) (i : Fin m) : Fin n := ⟨4*i.val+1,by omega⟩

theorem lt_last (p : 4*m ≤ n) (i : Fin m) : first p i < last p i := Nat.lt_succ_self _

def readings (w : Fin n → Z → ℝ) (V : Bool → Z → β) (E : Finset Z)
    (e : Z) (p : 4*m ≤ n) (i : Fin m) :=
  (star V E e).biUnion fun z => {w (first p i) z,w (last p i) z}

theorem mem_first (t : z ∈ star V E e) (p : 4*m ≤ n) (i : Fin m) :
    w (first p i) z ∈ readings w V E e p i :=
  mem_biUnion.mpr ⟨z,t,mem_insert_self ..⟩

theorem mem_last (t : z ∈ star V E e) (p : 4*m ≤ n) (i : Fin m) :
    w (last p i) z ∈ readings w V E e p i :=
  mem_biUnion.mpr ⟨z,t,mem_insert_of_mem (mem_singleton_self _)⟩

/-- A skipped row on the central edge orders all observations in one
group relative to those in any later group, even on disjoint edges. -/
theorem down (h : Falls V E w) (t : e ∈ E) (p : 4*m ≤ n) :
    Breadth.Down univ (readings w V E e p) := by
  refine ⟨fun i _ => ⟨_,mem_first (own t) p i⟩,?_⟩
  intro i _ j _ lt x u y v
  obtain ⟨z,r,s⟩ := mem_biUnion.mp u
  obtain ⟨f,l,g⟩ := mem_biUnion.mp v
  obtain ⟨r',a,q⟩ := mem_filter.mp r
  obtain ⟨l',b,d⟩ := mem_filter.mp l
  let k : Fin n := ⟨4*i.val+2,by omega⟩
  have g₁ : last p i < k := Nat.lt_succ_self _
  have g₂ : k < first p j := by change 4*i.val+2 < 4*j.val; omega
  apply lt_trans (b:=w k e)
  · rcases mem_insert.mp g with rfl|u
    · exact h b e t f l' d k _ g₂
    exact (mem_singleton.mp u).trans_lt (h b e t f l' d k _ (g₂.trans (lt_last p _)))
  rcases mem_insert.mp s with rfl|u
  · exact h a z r' e t q.symm _ k ((lt_last p _).trans g₁)
  exact (h a z r' e t q.symm _ k g₁).trans_eq (mem_singleton.mp u).symm

end
end Voronoi.StarAnnuli
