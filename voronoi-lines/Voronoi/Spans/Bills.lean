import Voronoi.Spans.Colors

/-!
# One point per disjoint occurrence of a projected set
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable {z : ι → Finset α → β} {c : β} {H : α × α → Finset ι}

theorem one_color (inward : Inside g z K) (low : ∀ i, a i ≤ i)
    (H : α × α → Finset ι) (c : β) :
    ∃ R : Finset (ι × Finset α), R.card ≤ (∑ e, (charge g a z H c e).card)*K ∧
      ∀ ⦃i S⦄, Required g a z H c S i → ∃ t, (t,S) ∈ R ∧ a i ≤ t ∧ t ≤ i := by
  let U (S : Finset α) := univ.filter (Required g a z H c S)
  choose V sub apart hit using fun S => choose_visits low (U S)
  let W := (univ : Finset (Finset α)).filter fun S => (U S).Nonempty
  let R := W.biUnion fun S => (V S).image fun t => (t,S)
  refine ⟨R,?_,?_⟩
  · have bound (T) (s : T ⊆ W) : T.card ≤ (support T).card * K := by
      apply inward c
      intro S m
      obtain ⟨i,p⟩ := (mem_filter.mp (s m)).2
      exact ⟨i,(mem_filter.mp p).2.1⟩
    have bill : R.card ≤ ∑ S ∈ W, (V S).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    refine bill.trans (weighted W _ _ bound ?_)
    exact fun S _ e m => (apart S).pay fun _ b =>
      Required.charged (mem_filter.mp (sub S b)).2 m
  intro i S h
  have p : i ∈ U S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨t,m,w⟩ := hit S i p
  have q : S ∈ W := mem_filter.mpr ⟨mem_univ _,i,p⟩
  exact ⟨t,mem_biUnion.mpr ⟨S,q,mem_image_of_mem (fun j => (j,S)) m⟩,w⟩

/-- A common counting rule inside each color suffices, without any
order comparison between colors. -/
theorem inner (inward : Inside g z K) (cost : Overlap g a z L)
    (low : ∀ i, a i ≤ i) : Inner g a (L*K) := by
  intro H
  let Z := univ.biUnion fun i => (g i).powerset.image (z i)
  choose R size cover using one_color inward low H
  refine ⟨Z.biUnion R,?_,?_⟩
  · intro i S s q h
    obtain ⟨t,m,b⟩ := cover (z i S) (i:=i) (S:=S) ⟨⟨s,q,rfl⟩,h⟩
    have u : z i S ∈ Z :=
      mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_powerset.mpr s)⟩
    exact ⟨t,mem_biUnion.mpr ⟨_,u,m⟩,b⟩
  refine card_biUnion_le.trans ((sum_le_sum (fun c _ => size c)).trans ?_)
  rw [← sum_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (charges cost _ _)

end
end Voronoi.Spans
