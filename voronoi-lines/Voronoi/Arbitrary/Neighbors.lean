import Voronoi.Arbitrary.LinkMass

/-!
# A label set of size proportional to the repeated groups
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open Plane

variable [Fintype α] {Z : Rep α → R3} {a₁ : Rep α}

def Share (L : α → Site R3) (x : R3) (t : ℝ) (a : Rep α) (j : α) :=
  ∃ y, Spoke L x t y a.1 ∧ Spoke L x t y j ∧
    key L x y a.1 = a ∧ winners L y ≠ winners L x

noncomputable def neighbors (L : α → Site R3) (x : R3) (t : ℝ) (a : Rep α) :=
  (singles L (winners L x) x).filter (Share L x t a)

noncomputable def nearby (L : α → Site R3) (x : R3) (t : ℝ) :=
  repeated L x ∪ (Short.vertices (repeated L x)).biUnion (neighbors L x t)

variable [Nonempty α]

theorem Link.few (link : Link L x t Z) (h : Good L x) (m : a₁.1 ∈ repeated L x) :
    (neighbors L x t a₁).card ≤ 2 := by
  by_contra! p
  obtain ⟨U,sub,k⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (neighbors L x t a₁).card from p)
  let e := (Fintype.equivFinOfCardEq (α:=↥U) (n:=3) (by simpa using k)).symm
  let f (j : Three) := (e j).val
  have inj : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  have pick (j : Three) : f j ∈ singles L (winners L x) x ∧ Share L x t a₁ (f j) :=
    mem_filter.mp (sub (e j).property)
  have diff (j : Three) : f j ≠ a₁.1 := fun q =>
    (mem_sdiff.mp m).2 (q ▸ (pick j).1)
  have u (j : Three) := mem_filter.mp (pick j).1
  choose g v using fun j => (pick j).2
  obtain ⟨y,z,ne,p₁,p₂,r,s⟩ := link.slice.both h
  let Y := insert y (insert z (Finset.univ.image g))
  have a : y ∈ Y := mem_insert_self _ _
  have b : z ∈ Y := mem_insert_of_mem (mem_insert_self _ _)
  have vg (j) : g j ∈ Y := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem g (mem_univ j)))
  have diff_g (w) (m : Exact L (winners L x) w) (j) : w ≠ g j := by
    intro q
    exact (v j).2.2.2 (q ▸ winners_eq m)
  have spoke (w) (m : Exact L (winners L x) w) (b : dist w x = t) (j) :
      Spoke L x t w (f j) := by
    refine ⟨b,?_,?_⟩
    · rw [mult,winners_eq m]
      exact (by decide : 2 ≤ 3).trans h.1.three
    · rw [winners_eq m]
      exact (u j).1
  obtain ⟨D⟩ := link.drawing Y
  exact D.no_three inj diff (fun j => (u j).2) a b ne vg (diff_g y r) (diff_g z s)
    (spoke y r p₁) (spoke z s p₂) (fun j => (v j).2.1) (fun j => (v j).1)
    (fun j => (v j).2.2.1)

theorem Link.nearby_size (link : Link L x t Z) (h : Good L x) :
    (nearby L x t).card ≤ 5*loadAt L x := by
  have g := Storage.union_card_le (Short.vertices (repeated L x)) (neighbors L x t) (B:=2)
    (fun a ha => link.few h (mem_product.mp ha).1)
  rw [Short.vertices_size] at g
  unfold nearby loadAt
  exact (Finset.card_union_le _ _).trans (by omega)

theorem Link.proper_sub (link : Link L x t Z) (hy : dist y x = t)
    (diff : winners L y ≠ winners L x) (m : i ∈ repeated L x) (hi : i ∈ winners L y) :
    winners L y ⊆ nearby L x t := by
  intro j hj
  by_cases a : j ∈ singles L (winners L x) x
  · have ne : i ≠ j := fun z => (mem_sdiff.mp m).2 (z.symm ▸ a)
    have size : 2 ≤ mult L y := by
      by_contra! q
      exact ne (Finset.card_le_one.mp (show (winners L y).card ≤ 1 from Nat.le_of_lt_succ q)
        i hi j hj)
    exact mem_union_right _ (mem_biUnion.mpr ⟨key L x y i,
      mem_product.mpr ⟨m,mem_univ _⟩,
      mem_filter.mpr ⟨a,y,⟨hy,size,hi⟩,⟨hy,size,hj⟩,rfl,diff⟩⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨link.slice.sub hy hj,a⟩)

end Voronoi.Arbitrary
