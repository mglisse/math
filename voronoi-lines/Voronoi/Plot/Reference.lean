import Voronoi.Plot.Move

/-!
# A fixed reference contact for each short pair
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r s c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}

namespace Model
variable (f : Model S p)

/-- The contact of minimum transverse width suffices here.
It can serve even if its own mark has large H. -/
theorem reference :
    ∃ r : S.label × S.label → R3, ∀ i ∈ S.M, f.H i ≤ f.t i →
      10^39*dist (r (f.R.short i)) (f.pos i) ≤ S.d i := by
  let T := S.M.image f.R.short
  let C (x) := S.M.filter fun j => f.R.short j = x
  have used (x) (m : x ∈ T) : (C x).Nonempty := by
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact ⟨i,mem_filter.mpr ⟨u,rfl⟩⟩
  choose! j mem small using fun x m => exists_min_image (C x) f.width (used x m)
  refine ⟨fun x => f.pos (j x),?_⟩
  intro i m a
  have b : f.R.short i ∈ T := mem_image_of_mem _ m
  have l := mem_filter.mp (mem _ b)
  exact f.fixed m l.1 l.2.symm (small _ b i (mem_filter.mpr ⟨m,rfl⟩)) a

theorem above (m : i ∈ S.M) (o : ℤ) : S.d i < Ticks.pow16 (f.coarse o i) := by
  have := f.order m o
  exact Ticks.below (lt_of_le_of_lt (f.front m).1 this.2.2.2.1)

theorem time_room (m : i ∈ S.M) (o : ℤ) :
    10^100*Ticks.pow16 (f.far o i) < f.t i := by
  have d := f.outer m o
  have l : diam (S:=S) i + f.q i ≤ Ticks.tick (f.t i) := (f.raised m).1
  have := f.enough m
  have z : (10:ℝ)^100 ≤ Ticks.pow16 100 := by
    rw [show Ticks.pow16 100 = (16:ℝ)^(100:ℕ) from zpow_natCast _ (100:ℕ)]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact Ticks.jump (Ticks.pos _) (f.pt m) z (by rw [Ticks.exact_level]; omega)

theorem span (m : i ∈ S.M) (o : ℤ) :
    f.last i ≤ lower (S:=S) i ∧ lower (S:=S) i ≤ f.coarse o i ∧
    f.coarse o i ≤ f.wide i := by
  have := f.order m o
  omega

theorem over_len (m : i ∈ S.M) : f.len i ≤ mid (S:=S) i := by
  have l := (f.order m 0).1
  exact (Ticks.less (div_pos (S.positive_d _ m) (by norm_num)) l).le

theorem over_height (m : i ∈ S.M) : f.height i ≤ mid (S:=S) i := by
  unfold mid
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 20 ≤ 300)) (f.ph m).le).trans (f.fine m)

end Model

end
end Voronoi.Plot
