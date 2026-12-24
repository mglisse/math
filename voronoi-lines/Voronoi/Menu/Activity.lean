import Voronoi.Menu.Lottery

/-!
# Thresholds for records and directions
-/

namespace Voronoi.Menu

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α β κ ι : Type} {n m k b r C D M L : ℕ}
variable {v : β → α} {x : α} {e : β} {i j t : ι} {z : κ}

variable [Fintype ι] [LinearOrder ι]
variable {ask : Atom κ β ι → Atom κ β ι → Prop}
variable {P : α → Finset ι} {A : β → Finset ι} {R : Finset κ}

variable [Fintype β]
variable {w : α → ι → ℝ}

variable [Fintype α]

variable [Fintype κ]

namespace Mix

variable (f : Mix v ask C D)

def tick (e : β) (i : ι) := ⌊4 * f.start e i⌋₊
def hot (e : β) (i : ι) := 1 ≤ 2 * f.live e i
def keep := univ.filter (fun z : κ => 1 ≤ 2 * f.support (.inl z))
def out (x : α) (t : ι) := (rows v x).filter (fun e => 1 ≤ 4 * f.live e t)
def slots (e : β) := (univ.filter (f.hot e)).image (f.tick e)

theorem fits (z : Atom κ β ι) :
    1 ≤ 2 * f.support z ↔ Sum.elim (· ∈ f.keep) (Function.uncurry f.hot) z := by
  rcases z with z|⟨e,i⟩ <;> simp [keep,live,hot]

theorem covers : Meets ask (· ∈ f.keep) f.hot := by
  intro a b h
  rw [← fits,← fits]
  by_contra! h'
  linarith only [f.serves h,h'.1,h'.2]

theorem included (a : f.hot e j) (l : i ≤ t) (r : t ≤ j)
    (g : f.tick e i = f.tick e j) : e ∈ f.out (v e) t := by
  refine mem_filter.mpr ⟨mem_rows.mpr rfl,?_⟩
  have x : (f.tick e j : ℝ) ≤ 4 * f.start e t := by
    rw [← g]
    exact (Nat.floor_le (mul_nonneg (by norm_num)
      ((f.nonneg _).trans (f.begun e i)))).trans
      (mul_le_mul_of_nonneg_left (f.increasing e l) (by norm_num))
  have b : 4 * f.start e j < (f.tick e j : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold hot at a
  linarith only [a,x,b,f.rise e r]

theorem slot (a : f.hot e i) : f.tick e i ∈ f.slots e :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,a⟩)

end Mix

end
end Voronoi.Menu
