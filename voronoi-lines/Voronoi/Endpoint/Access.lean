import Voronoi.Endpoint.Rebuild
import Voronoi.Rounding.Recover

/-!
# Reading a rounded interval of one of the local orders
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {k n C D K t : ℕ}

/-- A spatial ordering. A position is known at resolution r if it
satisfies Near. An interval whose coalescence level is at least r
can be read by checking only the specified sample of times. -/
structure Board (φ : α → ι → ι) (B : α × α → Finset ι) (L : ℕ) where
  level : α → ι → ι → ℕ
  triangle : ∀ x i j k, level x i j ≤ max (level x i k) (level x k j)
  symm : ∀ x i j, level x i j = level x j i
  Near : α → ι → ι → ℕ → Prop
  transfer : ∀ x y i j, (i ∈ B (x,y) ∨ i ∈ B (y,x)) →
    (j ∈ B (x,y) ∨ j ∈ B (y,x)) → ∀ r, level x i j ≤ r →
    Near x i j r ∧ Near y i j r
  sample : α → ι → ℕ → Finset ι
  small : ∀ x u r, (sample x u r).card ≤ L
  read : ∀ x u i j r, Near x u i r → r ≤ level x i j →
    ∃ l ∈ sample x u r, min (φ x i) (φ x j) ≤ l ∧ l ≤ max (φ x i) (φ x j)

variable {S : ι → Finset α} {L : ℕ}

namespace Decode

variable (f : Flow B C D φ) (G : Board φ B L)
variable {e f' : Record ι α} {i j r : ι} {x y : α}

/-- Times at which a given slot of a directed pair can be used. -/
def serves (e : Record ι α) :=
  univ.filter fun i =>
    (i ∈ B e.2 ∨ i ∈ B e.2.swap) ∧
    1 ≤ 2*f.live e.2.1 e.2.2 (φ e.2.1 i) ∧
    e.1 = f.first e.2.1 e.2.2 (φ e.2.1 i)

def look (x : α) (r : ι) : Finset (Record ι α) :=
  (f.out r x).image fun y => (f.first x y r,x,y)

theorem look_card (x : α) (r : ι) :
    (look f x r).card ≤ 4*D := card_image_le.trans (f.out_size _ _)

omit [Fintype ι] in
theorem tick_mono (x y : α) : Monotone (f.tick x y) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left (f.increasing x y h) (by norm_num))

theorem lookup (a : i ∈ serves f e) (b : j ∈ serves f e)
    (l : φ e.2.1 i ≤ r) (u : r ≤ φ e.2.1 j) : e ∈ look f e.2.1 r := by
  obtain ⟨_,_,p⟩ := (mem_filter.mp a).2
  obtain ⟨_,h,q⟩ := (mem_filter.mp b).2
  have eq := p.symm.trans q
  have w := f.warm h ((eq ▸ f.first_le e.2.1 e.2.2 (φ e.2.1 i)) |>.trans l) u
  have t := tick_mono f e.2.1 e.2.2
  have v := le_antisymm (t u) (by
    rw [← f.first_tick _ _ (φ e.2.1 j),← eq,f.first_tick]
    exact t l)
  exact mem_image.mpr ⟨e.2.2,mem_filter.mpr ⟨mem_univ _,w⟩,by simp [f.first_eq v,← q]⟩

end Decode

end
end Voronoi.Endpoint
