import Voronoi.Tickets.Three

/-!
# Separate the triples found by a lookup from those requiring actual records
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
variable {a : Trio ι α} {c : Bool} {q : ι → τ}

/-- Each of the three pairs must be accessible. -/
def All (R : Book α τ) (a : Trio ι α) (i : ι) (l t : τ) :=
  ∀ r, Access R l t (a.pair r i).1 (a.pair r i).2

theorem all_of (h : Access R l t (a.x i) (a.y i))
    (d : ∀ c, Access R l t (a.atEnd c i) (a.z i)) : All R a i l t := by
  rintro (_|c)
  · exact h
  exact d c

theorem All.access (u : All R a i l t)
    (m : x ∈ a.labels i) (n : y ∈ a.labels i) (b : x ≠ y) : Access R l t x y := by
  obtain ⟨r,h⟩ := a.pairs _ m n b
  specialize u r
  rcases h with z|z
  · rw [z] at u; exact u
  rw [z] at u
  exact u.symm

def Hidden (R : Book α τ) (a : Trio ι α) (i : ι) (l t : τ) :=
  ∀ r, ¬ Active R l t (a.pair r i).1 (a.pair r i).2

theorem hidden (v : a.Valid I) (m : i ∈ I) (chain : ChainAt l)
    (le : l ≤ t) (u : All R a i l t) (miss : a.labels i ∉ R.decode) :
    Hidden R a i l t := by
  intro r h
  obtain ⟨p,q,d⟩ := v.pair m r
  exact miss (recover chain le (v.2 _ m) (fun _ x _ y w => u.access x y w) (active h p q d))

theorem Hidden.row (w : Hidden R a i l t) (u : All R a i l t) (r) :
    Row R l t (a.pair r i).1 (a.pair r i).2 :=
  (u r).resolve_right (w r)

theorem remain (v : a.Valid I) (d : R.degree D)
    (chain : ∀ i ∈ I, ChainAt (p i)) (le : ∀ i ∈ I, p i ≤ q i)
    (u : ∀ i ∈ I, All R a i (p i) (q i)) :
    ∃ J ⊆ I, I.card ≤ R.rows.card * (3 * D) + J.card ∧
      ∀ i ∈ J, Hidden R a i (p i) (q i) := by
  let J := I.filter fun i => a.labels i ∉ R.decode
  refine ⟨J,filter_subset _ _,?_,?_⟩
  · have s : I.image a.labels ⊆ R.decode ∪ J.image a.labels := by
      intro x m
      obtain ⟨i,n,rfl⟩ := mem_image.mp m
      by_cases h : a.labels i ∈ R.decode
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨n,h⟩))
    rw [← card_image_of_injOn v.1]
    exact (card_le_card s).trans ((card_union_le _ _).trans
      (Nat.add_le_add (decode_size d) card_image_le))
  intro i m
  obtain ⟨z,k⟩ := mem_filter.mp m
  exact hidden v z (chain _ z) (le _ z) (u _ z) k

theorem here (h : ∀ i ∈ I, Row R (p i) (p i) (e i).1 (e i).2) :
    units I e p ≤ 2*R.rows.card := by
  let f := fun r : τ × α × α => (r.2,r.1)
  let g := fun r : τ × α × α => (r.2.swap,r.1)
  have s : (I.image fun i => (e i,p i)) ⊆ R.rows.image f ∪ R.rows.image g := by
    intro x m
    obtain ⟨i,n,rfl⟩ := mem_image.mp m
    obtain ⟨r,l,z,q,w⟩ := h _ n
    rcases z with ⟨a,b⟩|⟨a,b⟩
    · exact mem_union_left _ (mem_image.mpr ⟨r,l,Prod.ext (Prod.ext a b) (le_antisymm w q)⟩)
    exact mem_union_right _ (mem_image.mpr ⟨r,l,Prod.ext (Prod.ext b a) (le_antisymm w q)⟩)
  rw [two_mul]
  exact (card_le_card s).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem at_times (v : a.Valid I) (d : R.degree D)
    (chain : ∀ i ∈ I, ChainAt (p i)) (u : ∀ i ∈ I, All R a i (p i) (p i))
    (local₀ : a.Local I p L) : I.card ≤ R.rows.card * (3*D + 6*L) := by
  obtain ⟨J,s,y,z⟩ := remain v d chain (q:=p) (fun _ _ => le_rfl) u
  have b (r) : units J (a.pair r) p ≤ 2*R.rows.card :=
    here (fun i m => (z i m).row (u _ (s m)) r)
  have k : a.cost J p ≤ 6*R.rows.card :=
    (Nat.add_le_add (Nat.add_le_add (b none) (b (some false))) (b (some true))).trans_eq
      (by ring)
  exact y.trans ((Nat.add_le_add_left ((local₀.sub s).count.trans
    (Nat.mul_le_mul_right L k)) _).trans_eq (by ring))

end
end Voronoi.Tickets
