import Voronoi.Clusters.Reverse

/-!
# The shortest chord and a choice of isolated contact
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

theorem length_dist (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    ShortPairs.length S i x y = dist (S.Q i x) (S.Q i y) := by
  rw [dist_comm,dist_eq_norm]
  rfl

theorem triangle (S : Sample R3 χ) (i : Finset S.label) (x y z : S.label) :
    ShortPairs.length S i x z ≤ ShortPairs.length S i x y + ShortPairs.length S i y z := by
  simp only [length_dist]
  exact dist_triangle _ _ _

structure Minimum (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  least : ∀ ⦃u v⦄, S.Hit i u v → ShortPairs.length S i x y ≤ ShortPairs.length S i u v

theorem minimum (m : i ∈ S.M) : ∃ x y, Minimum S i x y := by
  have two : 1 < i.card := by rw [S.s.size i m]; omega
  obtain ⟨x,h,y,l,d⟩ := one_lt_card.mp two
  let E := (i ×ˢ i).filter (fun e => e.1 ≠ e.2)
  have f : E.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨h,l⟩,d⟩⟩
  obtain ⟨⟨u,v⟩,z,p⟩ := E.exists_min_image (fun e => ShortPairs.length S i e.1 e.2) f
  obtain ⟨b,c⟩ := mem_filter.mp z
  exact ⟨u,v,⟨m,(mem_product.mp b).1,(mem_product.mp b).2,c⟩,fun a b e =>
    p (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨e.left,e.right⟩,e.ne⟩)⟩

/-- On four labels the diameter after deleting one of them is
comparable to the shortest chord. On three labels this is automatic. -/
def Shape (S : Sample R3 χ) (K : ℝ) (i : Finset S.label) :=
  i.card = 4 → ∃ z ∈ i, ∀ u ∈ i.erase z, ∀ v ∈ i.erase z,
    ∀ x ∈ i, ∀ y ∈ i, x ≠ y → ShortPairs.length S i u v ≤ K*ShortPairs.length S i x y

theorem Minimum.omit (m : Minimum S i x y) (pk : 1 ≤ K) (s : Shape S K i) :
    ∃ z ∈ i, ∀ u ∈ i.erase z, ∀ v ∈ i.erase z,
      ShortPairs.length S i u v ≤ K*ShortPairs.length S i x y := by
  obtain ⟨h,l,r,d⟩ := m.hit
  by_cases b : i.card = 4
  · obtain ⟨z,f,g⟩ := s b
    exact ⟨z,f,fun _ a _ e => g _ a _ e x l y r d⟩
  have p := S.small
  have q := S.pk
  have hi := S.s.size i h
  have two : ({x,y} : Finset S.label).card = 2 := by simp [d]
  have sub : ({x,y} : Finset S.label) ⊆ i := by
    intro u g
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl|rfl <;> assumption
  obtain ⟨z,f,a⟩ : ∃ z ∈ i, z ∉ ({x,y} : Finset S.label) := by
    by_contra! h
    have := card_le_card (show i ⊆ {x,y} from fun _ m => h _ m)
    omega
  have eq : {x,y} = i.erase z := eq_of_subset_of_card_le
    (fun u e => mem_erase.mpr ⟨fun b => a (b ▸ e),sub e⟩) (by rw [card_erase_of_mem f]; omega)
  refine ⟨z,f,?_⟩
  rw [← eq]
  have v := length_pos m.hit
  have w := le_mul_of_one_le_left v.le pk
  intro u e a t
  simp only [mem_insert,mem_singleton] at e t
  rcases e with rfl|rfl <;> rcases t with rfl|rfl
  · simpa only [ShortPairs.length,sub_self,norm_zero] using v.le.trans w
  · exact w
  · rw [length_comm]; exact w
  simpa only [ShortPairs.length,sub_self,norm_zero] using v.le.trans w

end
end Voronoi.Clusters
