import Voronoi.Hulls.Tiled

/-!
# Combining counts with no partition cost per pair outside one spatial region
-/

namespace Voronoi.Hulls

open Finset Exponent Exponent.Count Nearest Budget Orders Short Anchors
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {ι β : Type} [Fintype ι] [LinearOrder ι]
variable {A : Finset R3} {f : Grid A} {w : R3 → ℕ} {g : ι → Finset S.label} {a : ι → ι}
variable {p : ι → R3} {t u : ι} {b D C K L n m : ℕ} {X Y Z : R3}

theorem partition (s : Spatial.Packing R3 8 D) (S : Sample R3 χ) :
    ∃ c : Finset S.label → ℕ, (S.M.image c).card ≤ D*2+1 ∧
      ∀ i ∈ S.M, Placed (S.piece c i) := by
  let A := S.M.biUnion (feet S)
  have inside (i) (hi : i ∈ S.M) : feet S i ⊆ A :=
    fun _ e => mem_biUnion.mpr ⟨i,hi,e⟩
  obtain ⟨F,u⟩ := grids s A
  choose! c low pad using fun i (h : i ∈ S.M) =>
    u _ (inside _ h) _ (S.positive_d i h) (exact_width h)
  refine ⟨c,?_,?_⟩
  · have sub : S.M.image c ⊆ range (D*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (low i hi)
    exact (card_le_card sub).trans_eq (card_range _)
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨A,F (c i),?_,fun _ h => inside _ (sub h),?_⟩
  · intro j hj
    obtain ⟨x,hx,_⟩ := (S.s.mark _ (sub hj)).attained
    exact ⟨_,mem_feet (S:=S) hx⟩
  intro j hj
  obtain ⟨m,e⟩ := mem_fiber.mp hj
  rw [← e]
  exact pad j m

/-- No price is charged for changing colors on a repeated pair
between disjoint spatial regions. The bound is linear in the local
multiplicity, uniformly over all values of that multiplicity. -/
theorem count (V : Motion χ) {u : ℕ → ℕ} (m : Repetition.Small u) :
    ∃ v, Repetition.Small v ∧ ∀ (S : Sample R3 χ) (L : ℕ),
      Paid (u (levels S.n)) L S →
      S.M.card ≤ (support S.M).card * ((L+1)*v (levels S.n)) := by
  obtain ⟨D,s⟩ := Spatial.packing R3 8
  obtain ⟨w,q,t⟩ := placed V m
  refine ⟨_,(Repetition.Small.const (D*2+1)).mul q,?_⟩
  intro S L bill
  obtain ⟨z,sz,good⟩ := partition s S
  let B := S.M.image z
  let A (b : ℕ) := S.M.filter fun j => z j = b
  have c : S.M.card = ∑ b ∈ B, (A b).card :=
    card_eq_sum_card_fiberwise (f:=z) (fun _ m => mem_image_of_mem z m)
  have pay (b) (l : b ∈ B) :
      (A b).card ≤ (support S.M).card * ((L+1)*w (levels S.n)) := by
    obtain ⟨i,p,rfl⟩ := mem_image.mp l
    have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    have eq : A (z i) = (S.piece z i).M := by
      ext j
      rw [Sample.inside]
      exact mem_filter
    rw [eq]
    exact (t _ L (bill.restrict sub) (good i p)).trans
      (Nat.mul_le_mul_right _ (card_le_card (support_mono sub)))
  have l := sum_le_sum pay
  rw [sum_const,smul_eq_mul] at l
  exact c.le.trans (l.trans ((Nat.mul_le_mul_right _ sz).trans_eq (by ring)))

end
end Voronoi.Hulls
