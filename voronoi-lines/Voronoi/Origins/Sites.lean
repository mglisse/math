import Voronoi.Origins.Price
import Voronoi.Light.Groups

/-!
# Choosing the sites on which to use the light edges
-/

namespace Voronoi.Origins

open Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition Heavy
variable [PartialOrder γ]

omit [PartialOrder γ] in
/-- Only three nodes per mark matter to the choice of group.
In particular the height or the number of ambient nodes can be
arbitrarily large. -/
theorem restrict_sites (r p s : ι → γ) (sz : I.card ≤ 2^h) (ne : I.Nonempty) :
    ∃ C : Finset γ, Fintype.card C ≤ 2^(h+2) ∧ ∃ c : γ → C,
      ∀ i ∈ I, (c (r i)).val = r i ∧ (c (p i)).val = p i ∧ (c (s i)).val = s i := by
  let C := (I.image r ∪ I.image p) ∪ I.image s
  have a : C.card ≤ I.card + I.card + I.card :=
    (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)
  have incl (i : ι) (m : i ∈ I) : r i ∈ C ∧ p i ∈ C ∧ s i ∈ C :=
    ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem r m)),
      mem_union_left _ (mem_union_right _ (mem_image_of_mem p m)),
      mem_union_right _ (mem_image_of_mem s m)⟩
  obtain ⟨i,m⟩ := ne
  let c (x : γ) : C := if y : x ∈ C then ⟨x,y⟩ else ⟨r i,(incl i m).1⟩
  have fix (x) (y : x ∈ C) : (c x).val = x := by simp [c,y]
  refine ⟨C,?_,c,fun i y => ⟨fix _ (incl i y).1,fix _ (incl i y).2.1,fix _ (incl i y).2.2⟩⟩
  rw [Fintype.card_coe,pow_add]
  omega

def overhead (h : ℕ) := bits (h+2)+2

theorem overhead_small : Small overhead := by
  have a : Small bits := Small.log.add (.const 1)
  apply (a.add (.const 4)).mono
  intro h
  have y : h + 2 < 2^(bits h + 2) := by
    have := bits_large h
    rw [pow_add]
    omega
  have t := Nat.log_lt_of_lt_pow (by omega) y
  change Nat.log 2 (h+2) + 1 + 2 ≤ bits h + 4
  omega

/-- At a path group there is one point below all the given nodes.
At an edge group we have one intermediate node and two marks in
each coarse cell certifying the inequalities at that node. -/
def Zone (I : Finset ι) (p r : ι → γ) (o : γ) :=
  (∀ i ∈ I, r i ≤ o) ∨ (∀ i ∈ I, o ≤ p i ∧
    (∃ j ∈ I, p j = p i ∧ r j ≤ o) ∧ (∃ j ∈ I, p j = p i ∧ o ≤ r j))

theorem below {C : Finset γ} (τ : Forest γ) : Forest C :=
  fun _ _ _ l m => τ l m

end
end Voronoi.Origins
