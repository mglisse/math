import Voronoi.Levels.Pairs
import Voronoi.Levels.Approach

/-!
# A multiple tie on the original level is isolated
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {W : Set R3}

def Triples (L : α → Site R3) (o x : R3) (W : Set R3) :=
  ∀ U, Triple L U x → ∀ y ∈ W, ∀ z ∈ W, H o y = H o z →
    y ∈ ties L U → z ∈ ties L U → y = z

theorem triple_near [Fintype α] (h : Ready L o x) :
    ∀ᶠ W in (𝓝 x).smallSets, Triples L o x W := by
  unfold Triples
  refine eventually_all.mpr fun U => eventually_all.mpr fun t => ?_
  obtain ⟨q⟩ := order_exists t.card
  obtain ⟨c⟩ := h.triple_box t q
  obtain ⟨V,m,inj⟩ := c.injective
  filter_upwards [eventually_smallSets_subset.mpr m] with W a y p z r e u v
  apply inj (a p) (a r)
  simp only [chart,gap,u _ q.mid _ q.left,u _ q.right _ q.left,
    v _ q.mid _ q.left,v _ q.right _ q.left,e,sub_self]

theorem isolate_pair (h : Ready L o x) (lines : Distinct L) (t : x ∈ ties L S)
    (c : Coincide L S x i j) (m : k ∈ S) (n : (L i).foot x ≠ (L k).foot x) :
    ∀ᶠ y in 𝓝 x, H o y = H o x → y ∈ ties L S → y = x := by
  have g : ∀ᶠ y in 𝓝 x, ∀ s, H o y = H o x → y ∈ ties L S →
      side L x i j s y = 0 → y = x := by
    refine eventually_all.mpr fun s => ?_
    obtain ⟨q⟩ := h.plane_box lines t c m n s
    obtain ⟨V,l,inj⟩ := q.injective
    filter_upwards [l] with y a d r f
    apply inj a (mem_of_mem_nhds l)
    have z : side L x i j s x = 0 := by simp [side]
    simp only [chart,f,z,d,gap,r _ c.left _ m,t _ c.left _ m,sub_self]
  filter_upwards [g] with y l d r
  obtain ⟨s,v⟩ := side_of_tie c.eq (r _ c.left _ c.right)
  exact l s d r v

theorem isolate_many [Fintype α] (h : Ready L o x) (lines : Distinct L) :
    ∀ᶠ y in 𝓝 x, H o y = H o x → 3 ≤ mult L y →
      ¬ Common L (winners L y) x → y = x := by
  have g : ∀ᶠ y in 𝓝 x, ∀ S : Finset α, x ∈ ties L S → 3 ≤ S.card → ¬ Common L S x →
      H o y = H o x → y ∈ ties L S → y = x := by
    refine eventually_all.mpr fun S => eventually_all.mpr fun t =>
      eventually_all.mpr fun n => eventually_all.mpr fun d => ?_
    by_cases sep : Separate L S x
    · obtain ⟨U,sub,k⟩ := Finset.exists_subset_card_eq n
      have q : Triple L U x := ⟨k,sub_ties t sub,sep.mono sub⟩
      obtain ⟨V,l,a⟩ := eventually_smallSets.mp (triple_near h)
      filter_upwards [l] with y b e m
      exact a V Set.Subset.rfl _ q y b x (mem_of_mem_nhds l) e (sub_ties m sub) q.equal
    · obtain ⟨i,m⟩ := repeat_exists.mpr sep
      obtain ⟨j,c⟩ := repeat_mem.mp m
      obtain ⟨k,l,ne⟩ := other_foot d i
      exact isolate_pair h lines t c l ne
  filter_upwards [g,winners_near L x] with y a m e n d
  exact a _ (sub_ties (exact_winners _ _).tied m) n d e (exact_winners _ _).tied

end Voronoi.Levels
