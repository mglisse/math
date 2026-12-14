import Voronoi.Germ.Expected

/-!
# Summing the exception bins without an extra logarithm
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Arbitrary.Draw

/-- An allowance for disjoint recorded quartets in every subfamily. -/
def ListCost (n G : ℕ) :=
  ∀ {α : Type} [Fintype α], Fintype.card α ≤ n →
    ∀ {L : α → Site R3}, Distinct L → ∀ V : Finset α, ∀ A : Finset R3,
    ∀ F : R3 → Finset (Finset α), (∀ x ∈ A, ListAt L V x (F x)) →
      ∑ x ∈ A, (F x).card ≤ G*V.card^2

variable [Fintype α] {A : Finset R3} {P : R3 → Finset α}

theorem bin (c : ListCost (Fintype.card α) G) (d : Distinct L)
    (q : ∀ x ∈ A, Fan.Core L x) (g : ∀ x ∈ A, Group L (winners L x) (P x) x)
    (p : 0 < b) (l : b ≤ Fintype.card α)
    (r : ∀ x ∈ A, b ≤ (winners L x \ P x).card ∧ (winners L x \ P x).card < 2*b) :
    (∑ x ∈ A, mult L x)*b ≤ 234*322*(G*(Fintype.card α)^2) := by
  let C := all α b
  let V := (Finset.univ : Finset α)
  let s (f : α → Color b) := (kept V f).card^2
  have lower := Finset.sum_le_sum (s:=A) fun x m =>
    (g x m).yield_bound (q x m) (r x m).1 (r x m).2
  rw [← sum_mul,← sum_mul,← Finset.mul_sum,Finset.sum_comm] at lower
  have high : (∑ f ∈ C, ∑ x ∈ A, earned L x f) ≤ G*∑ f ∈ C, s f := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => c le_rfl d _ _ (fun x => best L x (kept V f))
      fun _ _ => best_good _ _ _
  have cost : (∑ f ∈ C, s f)*width b^2 ≤ 322*(Fintype.card α)^2*C.card := by
    simpa only [card_univ] using second V (by simpa only [V,card_univ] using l) p
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (all_pos α b) (show 0 < width b by unfold width; omega))
  have w : b ≤ width b := by unfold width; omega
  calc
    _ ≤ (∑ x ∈ A, mult L x)*width b*(C.card*width b) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w)
    _ = ((∑ x ∈ A, mult L x)*C.card)*width b^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ lower
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high))
    _ = (234*G*((∑ f ∈ C, s f)*width b^2))*width b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost)
    _ = _ := by unfold C; ring

omit [Fintype α] in
theorem weighted_geometric {β : Type} {S : Finset β} {size mass : β → ℕ} {h : ℕ}
    (range : ∀ i ∈ S, 0 < size i ∧ size i ≤ h)
    (bound : ∀ b : ℕ, 0 < b → b ≤ h → ∀ B ⊆ S,
      (∀ i ∈ B, b ≤ size i ∧ size i < 2*b) → (∑ i ∈ B, mass i)*b ≤ n) :
    ∑ i ∈ S, mass i ≤ 2*n := by
  let D := S.sigma (fun i => Finset.range (mass i))
  have eq : D.card = ∑ i ∈ S, mass i := by simp [D,Finset.card_sigma]
  rw [← eq]
  apply geometric_bins (size:=fun z => size z.1) (h:=h) (fun z m => range _ (mem_sigma.mp m).1)
  intro b p l E sub e
  let B := E.image Sigma.fst
  have s : B ⊆ S := by
    intro i m
    obtain ⟨z,mz,rfl⟩ := mem_image.mp m
    exact (mem_sigma.mp (sub mz)).1
  have g (i) (mi : i ∈ B) : b ≤ size i ∧ size i < 2*b := by
    obtain ⟨z,m,rfl⟩ := mem_image.mp mi
    exact e z m
  have a : E ⊆ B.sigma (fun i => Finset.range (mass i)) :=
    fun z m => mem_sigma.mpr ⟨mem_image_of_mem _ m,(mem_sigma.mp (sub m)).2⟩
  have t := Finset.card_le_card a
  simp only [Finset.card_sigma,Finset.card_range] at t
  exact (Nat.mul_le_mul_right _ t).trans (bound b p l B s g)

theorem core_weight (c : ListCost (Fintype.card α) G) (d : Distinct L)
    (h : ∀ x ∈ A, Fan.Core L x) :
    ∑ x ∈ A, mult L x ≤ 2*(234*322*(G*(Fintype.card α)^2)) := by
  choose! P g using fun x m => maximal (h x m).2.2.2
  let size (x) := (winners L x \ P x).card
  refine weighted_geometric (h:=Fintype.card α) (size:=size)
    (fun x m => ⟨((g x m).others (h x m).1.2).1,card_le_univ _⟩) ?_
  intro b p l B s r
  exact bin c d (fun _ m => h _ (s m)) (fun _ m => g _ (s m)) p l r

end
end Voronoi.Germ
