import Voronoi.Orders.Colors
import Voronoi.Rounding.Recover

/-!
# Counting all the marks in a class
-/

namespace Voronoi.Orders

open Finset Timeline Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable [LinearOrder κ] {M N : Finset (Finset α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {E : Finset (α × α)} {T : Finset ι}
variable {r g : Finset α → ℕ} {φ : Finset α → ι} {z : Finset α → κ}
variable {b c X Y Z D m n k a : ℕ}

open Rounding

omit [Fintype α] in
theorem finite_time (M : Finset (Finset α)) (r : Finset α → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι) (φ : Finset α → ι),
      Respects M r φ := by
  let ι := Fin (M.sup r + 1)
  let φ : Finset α → ι := fun i =>
    if h : i ∈ M then ⟨r i,Nat.lt_succ_of_le (le_sup h)⟩ else 0
  refine ⟨ι,inferInstance,inferInstance,φ,?_⟩
  intro i hi j hj h
  unfold φ
  rw [dif_pos hi,dif_pos hj]
  exact h

theorem suitable_budget (s : Suitable M r X) (o : Respects M r φ) :
    Rounding.Budget (contract φ (occurrences M)) (X*(support M).card) X := by
  intro A P a c
  have eq : mass univ A = mass (support M) A := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro e _ b
    by_contra v
    obtain ⟨i,h⟩ := card_pos.mp (Nat.pos_of_ne_zero v)
    obtain ⟨j,m,_⟩ := mem_image.mp (a e h)
    exact b (mem_biUnion.mpr ⟨j,mem_occurrences.mp m⟩)
  rw [eq,← mul_add]
  exact s.2 M Subset.rfl o (fun e _ => a e) (fun e _ => c e (mem_univ _))

omit [Fintype α] [LinearOrder α] [Fintype ι] in
theorem time_inj (a : Set.InjOn r (↑M : Set (Finset α))) (o : Respects M r φ)
    {i j : Finset α} (hi : i ∈ M) (hj : j ∈ M) (e : φ i = φ j) : i = j := by
  rcases lt_trichotomy (r i) (r j) with l|u|l
  · exact (e.not_lt (o i hi j hj l)).elim
  · exact a hi hj u
  · exact (e.symm.not_lt (o j hj i hi l)).elim

omit [Fintype ι] in
theorem small (s : Suitable M r X) (o : Respects M r φ)
    (cap : ∀ i ∈ M, i.card ≤ 4) :
    Small (contract φ (occurrences M)) := by
  intro x t
  by_cases a : ∃ i ∈ M, φ i = t
  · obtain ⟨i,m,rfl⟩ := a
    refine le_trans (card_le_card ?_) (cap i m)
    intro y h
    rcases (mem_filter.mp h).2 with e|e
    · obtain ⟨j,u,w⟩ := mem_image.mp e
      obtain ⟨l,b⟩ := mem_occurrences.mp u
      rw [← time_inj s.1 o l m w]
      exact (mem_two.mp b).2.1
    · obtain ⟨j,u,w⟩ := mem_image.mp e
      obtain ⟨l,b⟩ := mem_occurrences.mp u
      rw [← time_inj s.1 o l m w]
      exact (mem_two.mp b).1
  · apply le_trans (b:=(∅ : Finset α).card) _ (by simp)
    apply card_le_card
    intro y h
    rcases (mem_filter.mp h).2 with e|e <;>
      obtain ⟨j,u,w⟩ := mem_image.mp e <;>
      exact (a ⟨j,(mem_occurrences.mp u).1,w⟩).elim

omit [Fintype α] [Fintype ι] in
theorem marked {i : Finset α} (m : i ∈ M) :
    Flow.Complete (contract φ (occurrences M)) i (φ i) := by
  intro x hx y hy ne
  rcases ne.lt_or_gt with a|a
  · exact .inl (mem_image_of_mem _ (mem_occurrences.mpr ⟨m,mem_two.mpr ⟨hx,hy,a⟩⟩))
  · exact .inr (mem_image_of_mem _ (mem_occurrences.mpr ⟨m,mem_two.mpr ⟨hy,hx,a⟩⟩))

def fee (X : ℕ) := 16 * X * (4*(4*Rounding.scale X))^2

theorem Good.count (h : Good M X) (p : 0 < X) (l : k ≤ 2)
    (size : ∀ i ∈ M, i.card = k+2) :
    M.card ≤ (support M).card * fee X := by
  rcases M.eq_empty_or_nonempty with rfl|⟨i,m⟩
  · simp
  have v : 1 < i.card := by rw [size _ m]; omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp v
  have pos : 0 < (support M).card := by
    apply card_pos.mpr
    rcases ne.lt_or_gt with a|a
    · exact ⟨(x,y),mem_biUnion.mpr ⟨i,m,mem_two.mpr ⟨hx,hy,a⟩⟩⟩
    · exact ⟨(y,x),mem_biUnion.mpr ⟨i,m,mem_two.mpr ⟨hy,hx,a⟩⟩⟩
  obtain ⟨r,s⟩ := h
  obtain ⟨ι,_,_,φ,o⟩ := finite_time M r
  have sm := small s o (fun j hj => by rw [size _ hj]; omega)
  have bd := cliques M (suitable_budget s o) sm (by positivity)
    (fun j hj => ⟨size j hj,_,marked hj⟩)
  have d : 0 < 4 * (4 * Rounding.scale X) := by unfold Rounding.scale; positivity
  have c := (Nat.pow_le_pow_left (Nat.mul_le_mul_right (4 * Rounding.scale X)
    (show k+2 ≤ 4 by omega)) k).trans (Nat.pow_le_pow_right d l)
  exact (bd.trans (Nat.mul_le_mul_left _ c)).trans_eq (by unfold fee; ring)

theorem Divided.count (h : Divided M a X) (p : 0 < X) (l : k ≤ 2)
    (size : ∀ i ∈ M, i.card = k+2) :
    M.card ≤ (support M).card * (a * fee X) := by
  obtain ⟨g,b,c⟩ := h
  have d : (M.image g).card ≤ a := by
    rw [← card_range a]
    exact card_le_card (image_subset_iff.mpr fun i m => mem_range.mpr (b i m))
  have sub : M ⊆ (M.image g).biUnion (piece M g) := fun i m =>
    mem_biUnion.mpr ⟨g i,mem_image_of_mem _ m,mem_filter.mpr ⟨m,rfl⟩⟩
  have one (j) (m : j ∈ M.image g) : (piece M g j).card ≤ (support M).card * fee X := by
    have r : piece M g j ⊆ M := filter_subset _ _
    exact ((c j m).count p l fun i z => size i (r z)).trans
      (Nat.mul_le_mul_right _ (card_le_card (support_mono r)))
  exact ((card_le_card sub).trans (Exponent.Storage.union_card_le _ _ one)).trans
    ((Nat.mul_le_mul_right _ d).trans_eq (by ring))

end
end Voronoi.Orders
