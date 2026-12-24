import Voronoi.Tilted.Data

/-!
# One aspect-ratio color per triple
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

theorem between (p : Data S a t) (h : Range S a m b) (mi : i ∈ S.M) :
    ∃ n, Powers.test n S.L i (S.X i) ∧ b i ≤ n+2 ∧ n ≤ b i+m := by
  have ex : ∃ n, 1 ≤ ceiling n*a i := ⟨_,h.lower mi⟩
  let n := Nat.find ex
  have r : 1 ≤ ceiling n*a i := Nat.find_spec ex
  have u : Precision.lower n*a i ≤ 1 := by
    cases z : n with
    | zero => simpa [Precision.lower] using p.one mi
    | succ k =>
      have s : k < Nat.find ex := by change k < n; omega
      exact (lt_of_not_ge (Nat.find_min ex s)).le
  obtain ⟨x,y,e,d⟩ := Bundle.achieved mi
  refine ⟨n,⟨_,Visits.measured i ⟨x,e.left⟩,Visits.positive mi (Subset.refl _) (by rw [p.size3 mi]; omega),
    ⟨x,e.left,y,e.right,?_⟩,?_⟩,?_,Nat.find_min' ex (h.lower mi)⟩
  · rw [measured p.toMeasurements mi,← mul_assoc]
    exact (mul_le_of_le_one_left (S.positive_d _ mi).le u).trans_eq d.symm
  · intro x l y q
    rw [measured p.toMeasurements mi,← mul_assoc]
    exact ((S.s.mark _ mi).spread x l y q).trans (le_mul_of_one_le_left (S.positive_d _ mi).le r)
  apply inc.le_iff_le.mp
  apply le_of_mul_le_mul_right _ (p.pa _ mi)
  linarith only [h.upper mi,r,mul_le_mul_of_nonneg_right (allowance n) (p.pa _ mi).le]

theorem colors (p : Data S a t) (h : Range S a m b) : ∃ z, Colors S m b z := by
  choose! n l u v using fun i mi => between p h (i:=i) mi
  refine ⟨fun i _ => n i,?_,fun i mi _ _ _ => u i mi,fun i mi _ _ _ => v i mi⟩
  intro i mi T sub sz
  rw [eq_of_subset_of_card_le sub (by rw [p.size3 mi]; exact sz)]
  exact l i mi

end
end Voronoi.Tilted
