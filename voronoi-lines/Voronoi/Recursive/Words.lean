import Voronoi.Recursive.Meetings

/-!
# The cost of the selected transitions
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {q₀ j₀ : ℕ}

open Agreement
open Fork
variable {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)}

variable [Nonempty ι] [Fintype α] [Fintype ι]

def moment (b r : ℕ) := Agreement.power r*b

theorem positive (p : 2 ≤ b) (r : ℕ) : 0 < moment b r :=
  Nat.mul_pos (Agreement.power_pos r) (by omega)

theorem sizes (g : Grid p) (P : α → Finset ι) (f : ℕ → ℕ) (r h b : ℕ) (c : Tag α ι) :
    (options g P f r h b c).card ≤
    (reduced g P f c).card^(moment b r)*(Agreement.cost r (2^h))^b :=
  (Agreement.words_size r (2^h) b _).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card_image_le _))

def fee (b r h j : ℕ) :=
  2*bill (moment b r) r (h+1)*(Agreement.cost r (2^j))^b

theorem transitions (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h)
    (s : Settled F P (cuts (moment b r) r (h+1))) :
    (F.flags (grade P) (2*Agreement.need r b)).card ≤ fee b r h j₀ * (C * weight P) := by
  let f := ceiling (moment b r) r (h+1)
  obtain ⟨y,a⟩ := assign F P (2*Agreement.need r b)
  rw [← billed q a]
  refine le_trans (Endpoint.charge (C:=C) (options g P f r j₀ b) (Fits g A) ?_ ?_) ?_
  · intro z hz
    obtain ⟨u,m,rfl⟩ := mem_image.mp hz
    exact permit (ready q (s _ (listed _ _ _ _)) (a u m))
      (ready q (s _ (listed _ _ _ _)) (a u m)) (Plot.mem_flags.mp m).2.1 size
  · intro t H r c
    exact shared test (bills one pack cmp q a r) t c
  refine (Nat.mul_le_mul_left _ (sum_le_sum
    (fun c _ => sizes g P f r j₀ b c))).trans ?_
  rw [← sum_mul]
  have z := moments g P card (positive p r) r
  exact (Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ z)).trans_eq (by unfold fee; ring)

end
end Voronoi.Recursive
