import Voronoi.Arbitrary.Counting

/-!
# First and second moments of the retained sample
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

namespace Draw

abbrev width (b : ℕ) := 32*b + 7

abbrev Color (b : ℕ) := Fin (width b)

def paint (b : ℕ) (u : Fin 7) : Color b := ⟨u,by unfold width; omega⟩

theorem paint_inj : Function.Injective (paint b) :=
  fun _ _ e => Fin.ext (congrArg (fun c : Color b => c.val) e)

def Keep (c : Color b) := ∃ u : Fin 7, c = paint b u

theorem keep_paint (b) (u) : Keep (paint b u) := ⟨u,rfl⟩

noncomputable def kept (H : Finset α) (f : α → Color b) := H.filter (fun i => Keep (f i))

theorem mem_kept {f : α → Color b} : i ∈ kept T f ↔ i ∈ T ∧ Keep (f i) := mem_filter

theorem kept_sub (T : Finset α) (f : α → Color b) : kept T f ⊆ T := filter_subset _ _

theorem few : (Finset.univ.filter (@Keep b)).card ≤ 7 := by
  have g : (Finset.univ.filter (@Keep b)) ⊆ Finset.univ.image (paint b) := by
    intro c m
    obtain ⟨u,e⟩ := (mem_filter.mp m).2
    exact mem_image.mpr ⟨_,mem_univ _,e.symm⟩
  simpa using (Finset.card_le_card g).trans card_image_le

variable {C : Finset (α → Color b)}

theorem conditional (i : α)
    (h : ∀ f ∈ C, ∀ c, Grid.setAt f i c ∈ C) :
    (C.filter fun f => Keep (f i)).card * width b ≤ C.card * 7 := by
  let swap (z : (α → Color b) × Color b) := (Grid.setAt z.1 i z.2,z.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨f,c⟩
    refine Prod.ext ?_ ?_
    · funext j
      by_cases a : i = j <;> simp [swap,Grid.setAt,a]
    · simp [swap,Grid.setAt]
  have sub : MapsTo swap ((C.filter fun f => Keep (f i)) ×ˢ Finset.univ : Finset ((α → Color b) × Color b))
      (C ×ˢ (Finset.univ.filter (@Keep b)) : Finset ((α → Color b) × Color b)) := by
    rintro ⟨f,c⟩ m
    obtain ⟨a,k⟩ := mem_filter.mp (mem_product.mp m).1
    exact mem_product.mpr ⟨h _ a _,mem_filter.mpr ⟨mem_univ _,k⟩⟩
  have e := Finset.card_le_card_of_injOn _ sub inv.injective.injOn
  rw [card_product,card_product,card_univ,Fintype.card_fin] at e
  exact e.trans (Nat.mul_le_mul_left _ few)

theorem weighted (T : Finset α) (C : Finset (α → Color b)) (cost : (α → Color b) → ℕ) :
    (∑ f ∈ C, (kept T f).card * cost f) =
    ∑ i ∈ T, ∑ f ∈ C with Keep (f i), cost f := by
  simp_rw [sum_filter]
  rw [Finset.sum_comm (s:=T)]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_filter]
  simp [kept]

variable [Fintype α]

noncomputable def all (α : Type) [Fintype α] (b : ℕ) : Finset (α → Color b) := Finset.univ

theorem all_pos (α : Type) [Fintype α] (b : ℕ) : 0 < (all α b).card := by
  haveI : Nonempty (Color b) := ⟨paint b 0⟩
  exact card_pos.mpr Finset.univ_nonempty

theorem single (i : α) (b : ℕ) :
    ((all α b).filter fun f => Keep (f i)).card * width b ≤ (all α b).card * 7 :=
  conditional i (fun _ _ _ => mem_univ _)

theorem first (T : Finset α) (b : ℕ) :
    (∑ f ∈ all α b, (kept T f).card) * width b ≤ T.card * ((all α b).card * 7) := by
  have e := weighted T (all α b) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at e
  rw [e,sum_mul]
  exact sum_flat (fun i _ => single i b)

omit [Fintype α] in
theorem restricted (T : Finset α) (i : α) (m : i ∈ T)
    (C : Finset (α → Color b))
    (h : ∀ j, j ≠ i → ∀ f ∈ C, ∀ c, Grid.setAt f j c ∈ C) :
    (∑ f ∈ C, (kept T f).card) * width b ≤ C.card * (T.card*7 + width b) := by
  have e := weighted T C (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at e
  rw [e,sum_mul]
  have d (j) (_ : j ∈ T) :
      (C.filter fun f => Keep (f j)).card * width b ≤
        C.card*7 + if i = j then C.card * width b else 0 := by
    by_cases q : i = j
    · rw [if_pos q]
      exact (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans (Nat.le_add_left _ _)
    · rw [if_neg q,add_zero]
      exact conditional j (h j (Ne.symm q))
  refine (Finset.sum_le_sum d).trans_eq ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq T i (fun _ => C.card * width b),if_pos m]
  ring

theorem second (T : Finset α) (rate : b ≤ T.card) (pos : 0 < b) :
    (∑ f ∈ all α b, (kept T f).card^2) * (width b)^2 ≤
      322 * T.card^2 * (all α b).card := by
  simp_rw [sq (kept T _).card]
  rw [weighted T (all α b) (fun f => (kept T f).card),sum_mul]
  have small : T.card*7 + width b ≤ T.card * 46 := by unfold width; omega
  have h (i) (m : i ∈ T) :
      (∑ f ∈ all α b with Keep (f i), (kept T f).card) * width b^2 ≤
        (all α b).card * 7 * (T.card * 46) := by
    let C := (all α b).filter fun f => Keep (f i)
    have c := restricted T i m C (by
      intro j d f hf k
      have g := (mem_filter.mp hf).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa only [Grid.setAt,if_neg d] using g⟩)
    rw [sq,← mul_assoc]
    refine (Nat.mul_le_mul_right _ c).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul (single i b) small
  exact (sum_flat h).trans_eq (by ring)

end Draw

end Voronoi.Arbitrary
