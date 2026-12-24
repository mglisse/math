import Voronoi.Visits.Width

/-!
# Replacing an arbitrary list of width ranges by dyadic indices
-/

namespace Voronoi.Visits

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α : Type} {S : Sample R3 χ} {i j T U : Finset S.label} {x y : S.label}
variable {e : S.label × S.label} {k n b D m : ℕ} {u v : ℕ → ℕ}
variable {X Y Z : R3} {d h r c σ K A B H : ℝ} {a : ℤ}

open Dyadic

def indices (n : ℕ) (H : ℝ) := Icc (idx H) (idx H+n)

theorem index_count (n : ℕ) (H : ℝ) : (indices n H).card ≤ n+1 := by
  rw [indices,Int.card_Icc]
  omega

theorem index_mem (big : K ≤ 2^n) (ph : 0 < h) (p : 0 < H)
    (lo : H ≤ h) (hi : h ≤ K*H) : idx h ∈ indices n H := by
  rw [indices,mem_Icc]
  constructor
  · by_contra! deny
    have d := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show idx h+1 ≤ idx H by omega)
    exact (Dyadic.upper h).not_ge ((d.trans (lower p)).trans lo)
  by_contra! deny
  have d : 2^n*H < h := by
    calc
      _ < 2^n*((2:ℝ)^(idx H+1)) :=
        mul_lt_mul_of_pos_left (Dyadic.upper _) (by positivity)
      _ = (2:ℝ)^((n:ℤ)+(idx H+1)) := by
        rw [← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      _ ≤ (2:ℝ)^idx h := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ _ := lower ph
  exact d.not_ge (hi.trans (mul_le_mul_of_nonneg_right big p.le))

/-- The list may change with the point and the pair. Only projected
triples and quartets need a range. -/
def Ranges (K : ℝ) (m : ℕ) (S : Sample R3 χ) :=
  ∀ (e : S.label × S.label) (Z : R3), ∃ B : Finset ℝ, B.card ≤ m ∧
    ∀ i ∈ S.M, ∀ T ⊆ i, e ∈ two T → 3 ≤ T.card →
      (∀ X ∈ Anchors.feet S i, dist Z X ≤ 512*S.d i) →
      ∃ H ∈ B, 0 < H ∧ H ≤ width S i T ∧ width S i T ≤ K*H

theorem listed (big : K ≤ 2^n) (p : Ranges K m S) :
    Subsets.Listed S (band S) (m*(n+1)) := by
  intro e Z
  obtain ⟨B,h,b⟩ := p e Z
  refine ⟨B.biUnion (indices n),(Storage.union_card_le _ _
    (fun _ _ => index_count _ _)).trans (Nat.mul_le_mul_right _ h),?_⟩
  intro i mi T sub l s a
  obtain ⟨H,z,d,r,y⟩ := b i mi T sub l s a
  exact mem_biUnion.mpr ⟨H,z,index_mem big (d.trans_le r) d r y⟩

end
end Voronoi.Visits
