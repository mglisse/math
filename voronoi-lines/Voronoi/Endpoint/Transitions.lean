import Voronoi.Endpoint.Charge

/-!
# A bound for every selected transition in the forest
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι]

def fee (b C d h : ℕ) :=
  C*(2*(d^b+1)*((Repetition.bits h+1)*6)^b)

theorem transitions (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (big : h^b ≤ 2^d)
    (s : Stable F P d) :
    (F.flags (grade P) (2*Cuts.need b)).card ≤ fee b C d h * weight P := by
  obtain ⟨f,y⟩ := assign F P (2*Cuts.need b)
  rw [← billed q y]
  refine le_trans (charge (C := C) (choices g P d h b) (Fits g A) ?_ ?_) ?_
  · intro z hz
    obtain ⟨u,m,rfl⟩ := mem_image.mp hz
    exact (ready q s (y u m)).permit (Plot.mem_flags.mp m).2.1 size
  · intro t H r c
    exact shared test (bills k pack cmp q y r) t c
  refine (Nat.mul_le_mul_left _ (sum_le_sum
    (fun c _ => choices_size g P d h b c))).trans ?_
  rw [← sum_mul]
  have z := g.moments P card big (by omega)
  exact (Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ z)).trans_eq (by unfold fee; ring)

def cutoff (b h : ℕ) := Repetition.bits h * b

theorem enough (p : 2 ≤ b) (h : ℕ) :
    h ≤ 2^(cutoff b h) ∧ h^b ≤ 2^(cutoff b h) := by
  have v := Nat.pow_le_pow_left (Repetition.bits_large h).le b
  rw [← pow_mul] at v
  constructor
  · rw [cutoff]
    exact (Repetition.bits_large h).le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (by omega)))
  · exact v

def expense (D b C h : ℕ) :=
  total D b C (cutoff b h) h (2*Cuts.need b) (fee b C (cutoff b h) h)

theorem split_count (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (A e).Nonempty → e ∈ U) :
    Fintype.card (Fork g A) ≤ expense D b C h * (U.card + weight P) := by
  obtain ⟨F,z,t⟩ := whole g A sub
  obtain ⟨n,l⟩ := enough p h
  have x := assuming_flags k pack cmp q p test size card n
    (fun _ s => transitions k pack cmp q p test size card l s) F
  rw [Plot.Cost,z,card_univ] at x
  exact x.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right t _))

end Fork

end
end Voronoi.Endpoint
