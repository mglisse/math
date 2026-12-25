import Voronoi.StarTriples.Half

/-!
# A three-edge test with order comparisons at the two shared vertices
-/

namespace Voronoi.StarTriples

open Finset Endpoint Log Log.Cut Log.Cut.Overlap Compression
open scoped Classical
noncomputable section

variable {Z α β ι : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b : ℕ} {a : Bool} {e x y z : Z} {j : β}
variable {P Q : ι → Z → Z → Prop} {U W : Finset ι}

/-- The order is x,e,z along the path. Write their pairs of labels
as (a,y), (u,y), (u,v). -/
structure Path (V : Bool → Z → β) (l : Z → α × α) (E : Finset Z) (e x z : Z) : Prop where
  center : e ∈ E
  first : x ∈ E
  last : z ∈ E
  right : V true e = V true x
  left : V false e = V false z
  start : l e ≠ l x
  finish : l e ≠ l z

theorem Path.labels (h : Path V l E e x z) (g : Bounded V l E L) :
    (l x).2 = (l e).2 ∧ (l z).1 = (l e).1 ∧ (l x).1 ≠ (l e).1 ∧ (l e).2 ≠ (l z).2 := by
  have a : (l x).2 = (l e).2 := g.fixed true h.first h.center h.right.symm
  have c : (l z).1 = (l e).1 := g.fixed false h.last h.center h.left.symm
  exact ⟨a,c,fun d => h.start (Prod.ext d.symm a.symm),fun d => h.finish (Prod.ext c.symm d)⟩

def cost (n L : ℕ) := 2^n * L

theorem graph (g : Bounded V l E L) (p : Total P) (q : Total Q)
    (many : 4*b ≤ W.card)
    (test : ∀ ⦃e x z⦄, Path V l E e x z → ∀ U ⊆ W, b ≤ U.card →
      (∀ i ∈ U, P i e x ∧ Q i e z) → False) :
    ThinAt V E (cost W.card L) := by
  let A := W.powerset.filter fun T => 2*b ≤ T.card
  let f (j : β) := A.biUnion fun T => misses V l E false Q T b j
  refine Thin.of_charged ⟨f,misses V l E true P W (2*b),?_,?_,?_⟩
  · intro j
    have t : A.card ≤ 2^W.card := (card_filter_le _ _).trans_eq (card_powerset _)
    exact (Exponent.Storage.union_card_le A _ (B:=L)
      (fun T m => few g q false j (mem_filter.mp m).2)).trans (Nat.mul_le_mul_right _ t)
  · intro j
    exact (few g p true j (k:=2*b) (W:=W) (by omega)).trans
      (Nat.le_mul_of_pos_left L (pow_pos (by decide) _))
  intro e m
  by_cases a : ∃ U ⊆ W, 2*b ≤ U.card ∧ Arm V l E true P e U
  · obtain ⟨T,sub,sz,x,mx,ve,ne,le⟩ := a
    refine .inl (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr sub,sz⟩,
      mem_filter.mpr ⟨m,rfl,?_⟩⟩)
    rintro ⟨U,u,c,z,mz,vz,nz,ge⟩
    exact test ⟨m,mx,mz,ve,vz,ne,nz⟩ U (u.trans sub) c fun i t => ⟨le i (u t),ge i t⟩
  exact .inr (mem_filter.mpr ⟨m,rfl,a⟩)

end
end Voronoi.StarTriples
