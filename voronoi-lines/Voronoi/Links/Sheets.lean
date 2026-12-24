import Voronoi.Links.Trace

/-!
# All quartets charged to one pair
-/

namespace Voronoi.Links

open Finset Filter Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors
open scoped Classical Topology
noncomputable section

variable {α : Type} [LinearOrder α] [Fintype α] {L : α → Site R3}
variable {M U F G : Finset (Finset α)} {S T W : Finset α}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α} {i j k l : α}
variable {n m d r s p h : ℕ} {f : ℕ → ℕ}

open Envelope

theorem sheet (h : Tested L M X c) (g : IsolatedAt L M X)
    (u : U ⊆ part L M X e) (l : Fintype.card α ≤ n)
    (v : Price f) {C : Sheet} (q : Chart (L e.1) (L e.2) C)
    (a : ∀ W ∈ U, On (L e.1) (L e.2) C (X W)) :
    U.card ≤ (link M e).card * f n := by
  choose! i j x t using a
  apply v n (competitors L e C) (link M e) ((short _ _).trans l) U i j
  · intro W m T r hi hj
    apply once h (u m) (u r)
    rw [← x _ m,← x _ r,hi,hj]
  · exact fun W m => meet h g (u m) q (x W m) (t W m)

theorem at_pair (h : Tested L M X c) (g : IsolatedAt L M X)
    (l : Fintype.card α ≤ n) (v : Price f) (e : α × α) :
    (part L M X e).card ≤ (link M e).card * (2*f n) := by
  rcases (part L M X e).eq_empty_or_nonempty with z|⟨W,m⟩
  · simp [z]
  obtain ⟨D,s,q,y⟩ := Bisectors.cover (separated h m)
  let A (C : Sheet) := (part L M X e).filter fun W => On (L e.1) (L e.2) C (X W)
  have incl : part L M X e ⊆ D.biUnion A := by
    intro T u
    obtain ⟨C,j,r⟩ := y _ (tied h u)
    exact mem_biUnion.mpr ⟨C,j,mem_filter.mpr ⟨u,r⟩⟩
  have b (C) (m : C ∈ D) : (A C).card ≤ (link M e).card * f n :=
    sheet h g (filter_subset _ _) l v (q _ m) (fun _ x => (mem_filter.mp x).2)
  refine (((card_le_card incl).trans card_biUnion_le).trans (sum_le_card_nsmul _ _ _ b)).trans ?_
  rw [smul_eq_mul,mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ s)

end
end Voronoi.Links
