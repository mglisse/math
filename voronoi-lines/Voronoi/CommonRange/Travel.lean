import Voronoi.CommonRange.Window

/-!
# Per-pair counts on a selected subfamily
-/

namespace Voronoi.CommonRange

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R K D H : ℝ}
variable {a t : Finset S.label → ℝ}

theorem between (χ : Option ℕ) (pk : 0 < K) :
    Guard.Bound (χ:=χ) (Travel.between K).applies (Rate .height 1) := by
  obtain ⟨f,s,y⟩ := window χ pk
  refine ⟨f,s,?_⟩
  rintro S ⟨d,h,q,T,p,l⟩
  obtain ⟨a,m,v⟩ := Paths.measurements q
  apply y S
  refine ⟨a,_,T,m,p,?_⟩
  intro i e
  exact ⟨(q _ e).1 ▸ (l _ e).1,(le_div_iff₀ (v _ e).2).mpr (l _ e).2⟩

theorem travel (χ : Option ℕ) (pk : 0 < K) :
    ∃ f, Rate .height 1 f ∧ ∀ {S : Sample R3 χ} {a t}, Paths.Measurements S a t →
      ∀ I, I ⊆ S.M → ∀ H : ℝ, (∀ i ∈ I, S.d i ≤ K*H ∧ H ≤ t i) →
        I.card ≤ (support I).card * f (levels S.n) := by
  obtain ⟨f,r,y⟩ := window χ pk
  refine ⟨f,r,?_⟩
  intro S a t m I s H u
  rcases I.eq_empty_or_nonempty with z|⟨i,l⟩
  · simp [z]
  have p := pos_of_mul_pos_right ((S.positive_d _ (s l)).trans_le (u _ l).1) pk.le
  exact y (S.within I s) ⟨a,t,H,m.sub s,p,u⟩

end
end Voronoi.CommonRange
