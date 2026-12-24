import Voronoi.Leaps.Records

/-!
# Adding three positions for every exceptional triple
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

def complete (g : ι → Finset α) (p q : ι → γ) (H : α × α → Finset γ) (e : α × α) :=
  H e ∪ ((univ.filter fun i => ¬ Covered g p q H i).filter fun i => e ∈ two (g i)).image p

omit [Fintype γ] [Fintype α] in
theorem complete_ok (low : ∀ i, p i ≤ q i) (H : α × α → Finset γ) (i : ι) :
    Covered g p q (complete g p q H) i := by
  intro e m
  by_cases z : Covered g p q H i
  · obtain ⟨d,h,q⟩ := z _ m
    exact ⟨d,mem_union_left _ h,q⟩
  exact ⟨p i,mem_union_right _ (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,z⟩,m⟩,rfl⟩),le_rfl,low _⟩

omit [Fintype γ] in
theorem complete_size (three : ∀ i, (g i).card = 3) :
    ∑ e, (complete g p q H e).card ≤ (∑ e, (H e).card) + #{i | ¬ Covered g p q H i}*9 := by
  let Z := univ.filter (fun i => ¬ Covered g p q H i)
  calc
    _ ≤ ∑ e, ((H e).card + ∑ i ∈ Z, if e ∈ two (g i) then 1 else 0) := by
      refine sum_le_sum fun e _ => (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine card_image_le.trans ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine Nat.add_le_add_left ?_ _
      rw [sum_comm]
      refine sum_le_card_nsmul _ _ _ (fun i _ => ?_)
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
      unfold two
      exact (card_filter_le _ _).trans_eq (by rw [card_product,three])

theorem all_pairs (tree : Branches.Tree γ F) (o : Walks w v) (low : ∀ i, p i ≤ q i)
    (three : ∀ i, (g i).card = 3) (inj : Function.Injective g)
    (pos : 0 < (support (univ.image g)).card) (sm : Fintype.card ι ≤ 2^h)
    (l : Steps g p q w m D) (r : Steps g p q v m D) :
    ∃ H, (∀ i, Covered g p q H i) ∧
      ∑ e, (H e).card ≤ (support (univ.image g)).card * (10*toll m h D F 1) := by
  obtain ⟨H,out,j,s,f⟩ := service tree o low (fun i => (three i).trans_le (by decide)) pos sm l r
  refine ⟨complete g p q H,complete_ok low H,(complete_size three).trans ?_⟩
  refine (Nat.add_le_add s (Nat.mul_le_mul_right _ ((missed tree low three j f inj).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s))))).trans ?_
  unfold toll
  ring_nf
  gcongr <;> nlinarith

end
end Voronoi.Leaps
