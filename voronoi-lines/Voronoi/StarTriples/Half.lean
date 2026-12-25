import Voronoi.StarTriples.Multiplicity

/-!
# A neighbor winning on half of a prescribed set of layers
-/

namespace Voronoi.StarTriples

open Finset Endpoint Log Log.Cut Log.Cut.Overlap Compression
open scoped Classical
noncomputable section

variable {Z α β ι : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b : ℕ} {a : Bool} {e x y z : Z} {j : β}
variable {P Q : ι → Z → Z → Prop} {U W : Finset ι}

def Total (P : ι → Z → Z → Prop) := ∀ i e x, P i e x ∨ P i x e

def Arm (V : Bool → Z → β) (l : Z → α × α) (E : Finset Z) (a : Bool)
    (P : ι → Z → Z → Prop) (e : Z) (U : Finset ι) :=
  ∃ x ∈ E, V a e = V a x ∧ l e ≠ l x ∧ ∀ i ∈ U, P i e x

def misses (V : Bool → Z → β) (l : Z → α × α) (E : Finset Z) (a : Bool)
    (P : ι → Z → Z → Prop) (W : Finset ι) (k : ℕ) (j : β) :=
  E.filter fun e => V a e = j ∧ ¬ ∃ U ⊆ W, k ≤ U.card ∧ Arm V l E a P e U

theorem few (g : Bounded V l E L) (t : Total P) (a : Bool) (j : β)
    (h : 2*k ≤ W.card) : (misses V l E a P W k j).card ≤ L := by
  refine g.one a (j:=j) (filter_subset _ _) (fun _ m => (mem_filter.mp m).2.1) ?_
  intro e m x n
  obtain ⟨me,ve,d⟩ := mem_filter.mp m
  obtain ⟨mx,vx,r⟩ := mem_filter.mp n
  by_contra ne
  have q := card_filter_add_card_filter_not (s:=W) (fun i => P i e x)
  by_cases b : k ≤ (W.filter fun i => P i e x).card
  · exact d ⟨_,filter_subset _ _,b,x,mx,ve.trans vx.symm,ne,fun _ u => (mem_filter.mp u).2⟩
  have c : k ≤ (W.filter fun i => ¬P i e x).card := by omega
  exact r ⟨_,filter_subset _ _,c,e,me,vx.trans ve.symm,Ne.symm ne,
    fun i u => (t i e x).resolve_left (mem_filter.mp u).2⟩

end
end Voronoi.StarTriples
