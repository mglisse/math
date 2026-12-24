import Voronoi.Radix.Share
import Voronoi.OneBand.Costs

/-!
# Recording one use of the grouping lemma

The argument can multiply the cost by any polynomial in the iterated
length. With one grouping step the binary length of the height is
divided by its own binary length. We keep the divisor on the left.
-/

namespace Voronoi.Once

open Agreement Repetition
noncomputable section

variable {r : ℕ} {u v : ℕ → ℕ}

def Cost (r : ℕ) (u : ℕ → ℕ) :=
  ∃ g, Bound r g ∧ ∀ h, u h * Radix.divisor h ≤ bits h * g h

namespace Cost

theorem mono (a : Cost r u) (b : ∀ h, v h ≤ u h) : Cost r v := by
  obtain ⟨f,s,d⟩ := a
  exact ⟨f,s,fun h => (Nat.mul_le_mul_right _ (b h)).trans (d h)⟩

theorem basic (a : Bound r u) : Cost r u :=
  ⟨u,a,fun h => (Nat.mul_le_mul_left _ (Radix.divisor_le h)).trans_eq (Nat.mul_comm ..)⟩

theorem add (a : Cost r u) (b : Cost r v) : Cost r (fun h => u h + v h) := by
  obtain ⟨f,s,d⟩ := a
  obtain ⟨g,t,e⟩ := b
  exact ⟨_,s.add t,fun h => by
    rw [add_mul,mul_add (bits h)]
    exact Nat.add_le_add (d h) (e h)⟩

theorem mul (a : Cost r u) (b : Bound r v) : Cost r (fun h => u h * v h) := by
  obtain ⟨f,s,d⟩ := a
  exact ⟨_,s.mul b,fun h => by
    rw [mul_right_comm,← mul_assoc (bits h)]
    exact Nat.mul_le_mul_right _ (d h)⟩

theorem left (a : Cost r u) (b : Bound r v) : Cost r (fun h => v h * u h) :=
  (a.mul b).mono fun _ => (Nat.mul_comm ..).le

theorem scale (a : Cost r u) (k : ℕ) : Cost r (fun h => k * u h) :=
  a.left (.const k)

theorem origin (r : ℕ) : Cost r Radix.fee :=
  ⟨_,.const 32,Radix.fee_bound⟩

theorem small (a : Cost 1 u) : Small u := by
  obtain ⟨g,b,y⟩ := a
  exact ((Small.log.add (.const 1)).mul b.small).mono fun h =>
    (Nat.le_mul_of_pos_right _ (Radix.divisor_pos h)).trans (y h)

end Cost

end
end Voronoi.Once
