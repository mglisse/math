import Voronoi.Leaps.Together
import Voronoi.Branches.Count

/-!
# A list of cells per pair for every triple with separated paths
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Branches
open scoped Classical
noncomputable section

variable {α ι γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i : ι}
variable {S : Finset α} {w v : γ → δ} {D F m h : ℕ}
variable {H : α × α → Finset γ} {out : γ → α → Finset α}

def Covered (g : ι → Finset α) (p q : ι → γ) (H : α × α → Finset γ) (i : ι) :=
  ∀ e ∈ two (g i), Meets p q (H e) i

omit [Fintype γ] [Fintype ι] in
/-- If every triple misses a record, a request can only be for a pair. -/
theorem pairs_only (three : ∀ i, (g i).card = 3) (miss : ∀ i, ¬ Covered g p q H i) :
    Supplies g p q H (book H ∅) := by
  intro i S sub sz hit
  have two₀ : S.card ≤ 2 := by
    by_contra! h
    obtain rfl := eq_of_subset_of_card_le sub (by rw [three]; omega)
    exact miss i hit
  obtain ⟨x,u,y,v,d⟩ := one_lt_card.mp (show 1 < S.card from sz)
  have pick (x y : α) (u : x ∈ S) (v : y ∈ S) (lt : x < y) :
      ∃ z, (z,S) ∈ book H ∅ ∧ p i ≤ z ∧ z ≤ q i := by
    have e : (x,y) ∈ two S := mem_two.mpr ⟨u,v,lt⟩
    obtain ⟨z,h,l,r⟩ := hit _ e
    have ss : ({x,y} : Finset α) ⊆ S := insert_subset u (singleton_subset_iff.mpr v)
    have eq := eq_of_subset_of_card_le ss (by simpa [lt.ne] using two₀)
    exact ⟨z,mem_union_right _ (mem_biUnion.mpr
      ⟨(x,y),mem_univ _,mem_image.mpr ⟨z,h,Prod.ext rfl eq⟩⟩),l,r⟩
  rcases d.lt_or_gt with l|l
  · exact pick x y u v l
  exact pick y x v u l

theorem missed (tree : Branches.Tree γ F) (low : ∀ i, p i ≤ q i)
    (three : ∀ i, (g i).card = 3) (u : Service g p q H out)
    (size : ∀ a x, (out a x).card ≤ D) (inj : Function.Injective g) :
    #{i | ¬ Covered g p q H i} ≤
      (2*∑ e, (H e).card) * (4*(D+1))^2 := by
  let Z := univ.filter (fun i => ¬ Covered g p q H i)
  let f : Z → ι := Subtype.val
  have m : ∀ i, ¬ Covered (g ∘ f) (p ∘ f) (q ∘ f) H i := fun i =>
    (mem_filter.mp i.property).2
  have v : Service (g ∘ f) (p ∘ f) (q ∘ f) H out :=
    fun i e l => u (i:=f i) (e:=e) l
  have eq : (univ.image (g ∘ f)).card = Z.card := by
    rw [card_image_of_injective _ (inj.comp Subtype.val_injective),card_univ,Fintype.card_coe]
  change Z.card ≤ _
  rw [← eq]
  have w := decoded tree (fun i => low (f i)) v size
    (pairs_only (fun i => three (f i)) m) (fun i => three (f i)) (by decide) (by decide)
  refine w.trans (Nat.mul_le_mul_right _ ?_)
  have b := book_size H ∅
  rw [card_empty] at b
  omega

end
end Voronoi.Leaps
