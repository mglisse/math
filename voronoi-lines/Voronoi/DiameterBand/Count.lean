import Voronoi.DiameterBand.Wide

/-!
# Exact minimizing sets from a hereditary rule on witnesses
-/

namespace Voronoi.DiameterBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R K D H : ℝ}

/-- Transfer a single exponential at the level of samples to exact
minimizer sets with chosen witnesses. -/
theorem count {Q : Sample R3 → Prop} (p : Guard.Bound Q (Rate .height 1)) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      ∀ a : 1 ≤ Fintype.card α, Fintype.card α ≤ n →
      ∀ (A : α → Site R3) (sk : Skew A), ∀ k : ℕ, ∀ (pk : 1 ≤ k) (cap : k ≤ 2),
      ∀ M : Finset (Finset α), Short.retained Q a sk pk cap M →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨f,s,c⟩ := p
  obtain ⟨g,b,y⟩ := RadiusBand.cover ((Rate.const 256).mul (s.input RadiusBand.levels_room))
  obtain ⟨C,m⟩ := LocalCosts.single b
  refine ⟨C,?_⟩
  intro n α _ _ a l A sk k pk cap M t
  obtain ⟨U,sub,cnt,h,w⟩ := t
  let S : Sample R3 := ⟨α,a,A,sk,k,pk,cap,U,h⟩
  have e : U.card ≤ (support U).card * f (levels (Fintype.card α)) := c S w
  have v := e.trans (Nat.mul_le_mul_right _ (card_le_card (support_mono sub)))
  refine cnt.trans ((Nat.mul_le_mul_left 256 v).trans ?_)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ ((y l).trans (m n))

theorem rule (r : Paths.Rule) (p : Guard.Bound (χ:=none) r.applies (Rate .height 1)) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ d h : Finset α → ℝ, ∀ M : Finset (Finset α), (∀ i ∈ M, Paths.Eligible A d h k i) →
      r.ok d h M → M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,b⟩ := count p
  refine ⟨C,?_⟩
  intro n α _ _ a l A sk k pk cap d h M t law
  refine b n a l A sk k pk cap M ?_
  let Q := fun i X D => d i = D ∧ Paths.Width A i X (h i)
  have choose (i) (m : i ∈ M) :
      i.card = k+2 ∧ ∃ X v D, Mark A i X v D ∧ Q i X D := by
    obtain ⟨s,X,u,v⟩ := t _ m
    obtain ⟨z,D,w⟩ := Leads.mark (χ:=none) u (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    rw [Aspect.diameter w] at v
    exact ⟨s,X,z,D,w,v⟩
  obtain ⟨U,sub,many,y,w⟩ := Short.color_marks sk cap choose
  exact ⟨U,sub,many,y,d,h,w,r.sub law sub⟩

end
end Voronoi.DiameterBand
