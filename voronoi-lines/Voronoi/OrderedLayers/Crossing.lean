import Voronoi.OrderedLayers.Bound

/-!
# Initial and final segments of the layers
-/

namespace Voronoi.OrderedLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {p t : ℕ} {L : Finset (Finset ι)} {v : α → β}

variable [LinearOrder ι]

def ends (W : Finset ι) : Finset (Finset ι) :=
  insert ∅ ((W.image fun i => W.filter (· ≤ i)) ∪ (W.image fun i => W.filter (i ≤ ·)))

theorem ends_card (W : Finset ι) : (ends W).card ≤ 2*W.card+1 := by
  refine (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans ?_) 1)
  rw [two_mul]
  exact Nat.add_le_add card_image_le card_image_le

def Once (W : Finset ι) (D : ι → α → ℕ) (e f : α) :=
  (∀ i ∈ W, ∀ j ∈ W, i ≤ j → earlier (D j) e f → earlier (D i) e f) ∨
  (∀ i ∈ W, ∀ j ∈ W, i ≤ j → earlier (D i) e f → earlier (D j) e f)

theorem Once.listed (q : Once W D e f) : word D W e f ∈ ends W := by
  let S := word D W e f
  have t : S ⊆ W := filter_subset ..
  rcases S.eq_empty_or_nonempty with z|w
  · exact mem_insert.mpr (.inl z)
  refine mem_insert_of_mem (mem_union.mpr ?_)
  rcases q with u|u
  · have h := S.max'_mem w
    refine .inl (mem_image.mpr ⟨_,t h,?_⟩)
    ext i
    exact ⟨fun l => (mem (mem_filter.mp l).1).mpr
      (u i (mem_filter.mp l).1 _ (t h) (mem_filter.mp l).2 ((mem (t h)).mp h)),
      fun l => mem_filter.mpr ⟨t l,le_max' _ _ l⟩⟩
  have h := S.min'_mem w
  refine .inr (mem_image.mpr ⟨_,t h,?_⟩)
  ext i
  exact ⟨fun l => (mem (mem_filter.mp l).1).mpr
    (u _ (t h) i (mem_filter.mp l).1 (mem_filter.mp l).2 ((mem (t h)).mp h)),
    fun l => mem_filter.mpr ⟨t l,min'_le _ _ l⟩⟩

theorem crossing (s : M ≤ Towers.tower r)
    (u : ∀ a e, e ∈ E → ∀ f, f ∈ E → e ≠ f → V a e = V a f → Once W D e f)
    (many : rounds k r ≤ W.card) (test : Safe V E W D (22*r+5) k (11*r+1) M) :
    E.card ≤ cost (rounds k r) r (2*rounds k r+1) * vertices V E := by
  obtain ⟨I,w,z⟩ := exists_subset_card_eq many
  apply count s (D:=D) (W:=I) (c:=fun _ => 0) _ z.ge (test.sub w Subset.rfl)
  intro a S h
  refine ⟨ends I,by rw [← z]; exact ends_card _,?_⟩
  intro x l y m v
  apply Once.listed
  rcases u _ _ (h.sub l) _ (h.sub m) (unequal v) (h.center l m) with g|g
  · exact .inl fun _ j _ o => g _ (w j) _ (w o)
  exact .inr fun _ j _ o => g _ (w j) _ (w o)

end
end Voronoi.OrderedLayers
