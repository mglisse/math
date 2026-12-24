import Voronoi.Double.Route

/-!
# Relating the conditional count to the pairs on the original labels
-/

namespace Voronoi.Double

open Origins Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition
variable [Fintype α]
variable [PartialOrder γ] [LinearOrder τ]
variable {C : ι → ι → Prop} {A : Bool → ι → γ} {z : ι → γ}

omit [Fintype α] in
/-- The order on the short pair can change in different classes. -/
theorem symmetric (E : Finset (α × α))
    (use₀ : ∀ i ∈ I, e i ∈ E ∨ (e i).swap ∈ E) : (I.image e).card ≤ 2*E.card := by
  have y : I.image e ⊆ E ∪ E.image Prod.swap := by
    intro x m
    obtain ⟨i,l,rfl⟩ := mem_image.mp m
    rcases use₀ _ l with a|a
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_image.mpr ⟨_,a,Prod.swap_swap _⟩)
  exact (card_le_card y).trans ((card_union_le ..).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (by ring)))

omit [Fintype α] in
theorem width_bound (E : Finset (α × α)) (v : ∀ r, ∀ i ∈ I,
    a.pair r i ∈ E ∨ (a.pair r i).swap ∈ E) : a.width I ≤ 6*E.card :=
  (Nat.add_le_add (Nat.add_le_add (symmetric E (v none)) (symmetric E (v (some false))))
    (symmetric E (v (some true)))).trans_eq (by ring)

open Exponent.Count
variable [LinearOrder α]
variable {M U : Finset (Finset α)} {a₀ : Trio (Finset α) α}

omit [Fintype α] in
theorem pairs (ok : a₀.Valid M) (rep : ∀ i ∈ M, a₀.labels i = i) :
    a₀.width M ≤ 6*(support M).card := by
  apply width_bound
  intro r i m
  have v := ok.pair m r
  rw [rep i m] at v
  rcases lt_or_gt_of_ne v.2.2 with l|l
  · exact .inl (mem_biUnion.mpr ⟨i,m,mem_two.mpr ⟨v.1,v.2.1,l⟩⟩)
  exact .inr (mem_biUnion.mpr ⟨i,m,mem_two.mpr ⟨v.2.1,v.1,l⟩⟩)

/-- The hypotheses on an individual class. Each index of the
class is precisely the triple of labels of its contacts. -/
def Class (h N : ℕ) (M : Finset (Finset α)) :=
  ∃ (a : Trio (Finset α) α) (γ τ : Type) (_nodes : PartialOrder γ)
    (_finite : Fintype γ) (_ne : Nonempty γ) (_order : LinearOrder τ) (F : ℕ)
    (p q d r z : Finset α → γ) (w w' : γ → τ) (C : Finset α → Finset α → Prop)
    (f : Finset α → ℤ), Tree γ F ∧ Walks w w' ∧ (∀ i ∈ M, a.labels i = i) ∧
    Route M a p q d r z w w' C f h F N

theorem Class.count (t : Class h N M) : M.card ≤ (support M).card * (6*rate h N) := by
  obtain ⟨a,γ,τ,order,finite,ne,l,F,p,q,d,r,z,w,w',C,f,b,o,s,u⟩ := t
  exact (u.count b o).trans ((Nat.mul_le_mul_right _ (pairs u.valid s)).trans_eq (by ring))

theorem selected (t : Sight.Select M L (Class h N)) :
    M.card ≤ (support M).card * (6*rate h N*L) := by
  rw [← mul_assoc]
  exact t.pay fun _ j _ q => q.count.trans
    (Nat.mul_le_mul_right _ (card_le_card (support_mono j)))

end
end Voronoi.Double
