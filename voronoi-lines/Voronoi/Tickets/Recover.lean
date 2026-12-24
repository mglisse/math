import Voronoi.Tickets.Bill

/-!
# One deletion along a chain of ancestors
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

variable [PartialOrder τ] {R W : Book α τ} {l t s : τ} {x y z : α} {S : Finset α}

open Exponent.Storage

/-- Earlier points of a branch are comparable. -/
def ChainAt (l : τ) := ∀ ⦃u v : τ⦄, u ≤ l → v ≤ l → u ≤ v ∨ v ≤ u

def Spans (R : Book α τ) (l t : τ) (a : τ × α × α) : Prop :=
  a.1 ≤ l ∧ ∀ u, a.1 ≤ u → u ≤ t → a.2.2 ∈ R.out u a.2.1

def Row (R : Book α τ) (l t : τ) (x y : α) : Prop :=
  ∃ a ∈ R.rows, Matches a x y ∧ l ≤ a.1 ∧ a.1 ≤ t

def Active (R : Book α τ) (l t : τ) (x y : α) : Prop :=
  ∃ a ∈ R.rows, Matches a x y ∧ Spans R l t a

def Access (R : Book α τ) (l t : τ) (x y : α) := Row R l t x y ∨ Active R l t x y

theorem Row.symm (h : Row R l t x y) : Row R l t y x := by
  obtain ⟨a,u,v,q⟩ := h
  exact ⟨a,u,v.symm,q⟩

theorem Active.symm (h : Active R l t x y) : Active R l t y x := by
  obtain ⟨a,u,v,q⟩ := h
  exact ⟨a,u,v.symm,q⟩

theorem Access.symm (h : Access R l t x y) : Access R l t y x :=
  Or.imp Row.symm Active.symm h

theorem Active.access (h : Active R l t x y) : Access R l t x y := .inr h

theorem Row.access (h : Row R l t x y) : Access R l t x y := .inl h

/-- A start inside the path suffices by itself. -/
theorem move (h : Active R s t x y) (r : s ≤ t) (u : l ≤ t)
    (chain : ChainAt t) : Access R l t x y := by
  obtain ⟨a,m,q,j,v⟩ := h
  exact (chain (j.trans r) u).elim (fun k => .inr ⟨a,m,q,k,v⟩)
    (fun k => .inl ⟨a,m,q,k,j.trans r⟩)

def candidates (R : Book α τ) (l t : τ) (S : Finset α) :=
  R.rows.filter fun a => Spans R l t a ∧ a.2.1 ∈ S ∧ a.2.2 ∈ S ∧ a.2.1 ≠ a.2.2

omit [PartialOrder τ] in
theorem matching {a : τ × α × α} (d : Matches a x y) (u : x ∈ S) (v : y ∈ S) (g : x ≠ y) :
    a.2.1 ∈ S ∧ a.2.2 ∈ S ∧ a.2.1 ≠ a.2.2 := by
  rcases d with ⟨p,q⟩|⟨p,q⟩
  · rw [p,q]; exact ⟨u,v,g⟩
  rw [p,q]; exact ⟨v,u,g.symm⟩

theorem active (h : Active R l t x y) (u : x ∈ S) (v : y ∈ S) (g : x ≠ y) :
    (candidates R l t S).Nonempty := by
  obtain ⟨a,m,d,w⟩ := h
  exact ⟨a,mem_filter.mpr ⟨m,w,matching d u v g⟩⟩

/-- Every pair stores a point in the segment or a direction through it.
If at least one direction is present, the triple can be read at a stored point. -/
theorem recover (chain : ChainAt l) (low : l ≤ t) (three : S.card = 3)
    (cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Access R l t x y)
    (use₀ : (candidates R l t S).Nonempty) : S ∈ R.decode := by
  obtain ⟨d,u,w⟩ := exists_minimal (use₀.image Prod.fst)
  obtain ⟨a,m,rfl⟩ := mem_image.mp u
  obtain ⟨_,⟨d,visit⟩,i,j,g⟩ := mem_filter.mp m
  have two : (S.erase a.2.2).card = 2 := by rw [card_erase_of_mem j,three]
  obtain ⟨x,u,y,v,k⟩ := one_lt_card.mp (show 1 < (S.erase a.2.2).card by omega)
  have ex : ∃ f ∈ R.rows, Matches f x y ∧ a.1 ≤ f.1 ∧ f.1 ≤ t := by
    rcases cover _ (mem_of_mem_erase u) _ (mem_of_mem_erase v) k with
      ⟨f,b,h,p,q⟩|⟨f,b,h,p,q⟩
    · exact ⟨f,b,h,d.trans p,q⟩
    have r : f ∈ candidates R l t S :=
      mem_filter.mpr ⟨b,⟨p,q⟩,matching h (mem_of_mem_erase u) (mem_of_mem_erase v) k⟩
    exact ⟨f,b,h,(chain d p).elim id (w (mem_image_of_mem Prod.fst r)),p.trans low⟩
  obtain ⟨f,b,h,l₀,r₀⟩ := ex
  have pair := matching h u v k
  have e : ({f.2.1,f.2.2} : Finset α) = S.erase a.2.2 :=
    eq_of_subset_of_card_le (insert_subset pair.1 (singleton_subset_iff.mpr pair.2.1))
      (by simp [pair.2.2,two])
  refine mem_biUnion.mpr ⟨f,b,?_⟩
  rw [e,generate,generate,singleton_biUnion]
  exact mem_image.mpr ⟨a.2.2,mem_biUnion.mpr ⟨a.2.1,mem_erase.mpr ⟨g,i⟩,
    visit f.1 l₀ r₀⟩,insert_erase j⟩

end
end Voronoi.Tickets
