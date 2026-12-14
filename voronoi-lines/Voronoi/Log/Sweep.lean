import Voronoi.Log.PlaneSteps

/-!
# A fixed number of moving-feet bands gives polylogarithmic sparse covers
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Sweep

open Nearest LiftedSlice Rate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {F : S.label → S.label → Prop}
variable {c d : Fin (S.k+2)} {a z : Fin b → ℝ}

def required (m : ℕ) := Fintype.card (Bool × Bool) * span m + 1
def budget (m b h : ℕ) := 16 * ((Fintype.card (Bool × Bool))^b * rankCost m h)

theorem required_pos (m : ℕ) : 0 < required m := Nat.succ_pos _

theorem poly (m b : ℕ) : Poly (budget m b) := by
  have p := ((Poly.const 2).mul Poly.var).pow 5
  have c := Cut.Overlap.cost_poly (Cut.Overlap.layers (loss m)+1)
  have e : Poly (count (Cut.Overlap.layers (loss m)+1)) := c.add c
  have u : Poly (sideCost m) := (Poly.const _).mul e
  have v : Poly (axisCost m) := (Poly.const _).mul u
  exact (Poly.const 16).mul ((Poly.const _).mul (p.mul (p.mul v)))

def patch (S : Sample E) (c d : Fin (S.k+2)) :=
  (univ : Finset S.label).filter (fun x => S.color x = c ∨ S.color x = d)

theorem signs_for {x y : S.label} (a : ℝ) (hx : S.color x = c) (hy : S.color y = d)
    (ne : c ≠ d) (lo : 0 ≤ a)
    {z : ℝ} (p : ∃ i, S.Hit i x y ∧ Band S i x y a z) :
    ∃ r : Bool × Bool, ∃ X, Occurs S.L (patch S c d) (signs S c r) x y X (a^2) (z^2) := by
  obtain ⟨i,m,h⟩ := p
  obtain ⟨r,u⟩ := side_exists ((S.L x).station (S.X i))
  obtain ⟨s,v⟩ := side_exists ((S.L y).station (S.X i))
  have g : Signed S (fun _ : Fin 1 => a) (fun _ => z) c d (fun _ => (r,s)) x y :=
    ⟨hx,hy,fun _ => ⟨i,m,h,u,v⟩⟩
  obtain ⟨X,p,b⟩ := g.win (V:=patch S c d) ne (fun _ h => (mem_filter.mp h).2)
    (mem_filter.mpr ⟨mem_univ _,.inl hx⟩) (mem_filter.mpr ⟨mem_univ _,.inr hy⟩) 0 rfl lo
  exact ⟨(r,s),X,p,b _ (.inl rfl),b _ (.inr rfl)⟩

theorem covers_moves (seed : Frame E) (codes : Gate.Codes E m)
    (many : required m ≤ b) (pos : ∀ t, 0 ≤ a t) (up : ∀ t, a t ≤ z t)
    (gaps : ∀ ⦃t u⦄, t < u → z t < a u)
    (w : ∀ ⦃x y⦄, F x y → Moves S a z x y) :
    Sparse univ F q (budget m b (Budget.levels S.n)) := by
  have pb : 0 < b := (required_pos m).trans_le many
  have diff ⦃x y⦄ (g : F x y) : S.color x ≠ S.color y := by
    obtain ⟨_,e,_⟩ := w g ⟨0,pb⟩
    exact e.ne_color
  refine Sample.by_roles diff ?_
  intro c d ne
  let C := fun r i x y => ∃ X,
    Occurs S.L (patch S c d) (signs S c r) x y X (a i ^ 2) (z i ^ 2)
  refine Sparse.steps (m:=span m) C many ?_ ?_
  · intro x y g i
    exact signs_for _ g.1 g.2.1 ne (pos i) (w g.2.2 i)
  intro r t
  let d' := Count.tail t
  refine common (A:=S.L) (s:=signs S c r) (V:=patch S c d)
    (left:=fun x => S.color x = c) (L:=fun i => a (d' i)^2) (H:=fun i => z (d' i)^2)
    seed codes S.skew (Budget.levels_large S.n).le ?_ ?_ (fun _ _ g k => g.2 k.succ)
  · intro x y g
    exact ⟨g.1.1,fun e => ne (e.symm.trans g.1.2.1)⟩
  · intro i j ij
    exact pow_lt_pow_left₀ (gaps (d'.strictMono ij)) ((pos _).trans (up _)) (by decide)

def test (seed : Frame E) (codes : Gate.Codes E m) (q : ℕ) : MovingTest E q :=
  ⟨required m,budget m,fun {_ _ _ _ _} many pos up gaps =>
    covers_moves seed codes many pos up (fun _ _ lt => (one_mul _).symm.trans_lt (gaps lt))⟩


end Sweep

end Voronoi.Log
