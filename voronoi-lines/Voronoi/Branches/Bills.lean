import Voronoi.Branches.Colors

/-!
# Counting the records of surviving label sets on the paths
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

open Spans (Inside weighted)
variable {z : ι → Finset α → β}

def Inner (g : ι → Finset α) (p q : ι → γ) (K : ℕ) :=
  ∀ H, ∃ R, Supplies g p q H R ∧ R.card ≤ (∑ e, (H e).card)*K

omit [Fintype γ] in
theorem one_color (τ : Tree γ F) (inward : Inside g z K) (low : ∀ i, p i ≤ q i)
    (H : α × α → Finset γ) (c : β) :
    ∃ R : Finset (γ × Finset α), R.card ≤ (∑ e, (charge g p q z H c e).card)*K ∧
      ∀ ⦃i S⦄, Required g p q z H c S i → ∃ t, (t,S) ∈ R ∧ p i ≤ t ∧ t ≤ q i := by
  let U (S : Finset α) := univ.filter (Required g p q z H c S)
  choose V sub apart hit using fun S => choose_visits τ low (U S)
  let W := (univ : Finset (Finset α)).filter fun S => (U S).Nonempty
  let R := W.biUnion fun S => (V S).image fun t => (p t,S)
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
  have at₀ : i ∈ U S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨t,m,w⟩ := hit S i at₀
  have q : S ∈ W := mem_filter.mpr ⟨mem_univ _,i,at₀⟩
  exact ⟨p t,mem_biUnion.mpr ⟨S,q,mem_image_of_mem (fun j => (p j,S)) m⟩,w⟩

omit [Fintype γ] in
/-- A common counting rule inside each color suffices, without any
order comparison between colors. -/
theorem inner (τ : Tree γ F) (inward : Inside g z K) (cost : Overlap g p q z L)
    (low : ∀ i, p i ≤ q i) : Inner g p q (L*K) := by
  intro H
  let Z := univ.biUnion fun i => (g i).powerset.image (z i)
  choose R size cover using one_color τ inward low H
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
end Voronoi.Branches
