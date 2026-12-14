import Voronoi.LinearSlice.Draw

/-!
# Excluding the last visit and changes in affine order
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Set Reach
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}

open Finset

variable {B : Fin b → ℝ} {Y : Fin b → R3} {S : Finset α}

/-- Two failures would put a failing height between two heights
satisfying the same strict affine inequality. -/
theorem one_change (f : View) (M N : Site R3) {Z : Fin b → ℝ}
    (lo : ∀ t, Z t < B t) (hi : ∀ ⦃t u⦄, t < u → B t < Z u) :
    Usually 1 (fun t => (f.loc M (B t)).re < (f.loc N (B t)).re →
      (f.loc M (Z t)).re < (f.loc N (Z t)).re) := by
  unfold Usually
  apply card_le_one.mpr
  intro t a u c
  simp only [mem_filter,Classical.not_imp] at a c
  rcases lt_trichotomy t u with l|l|l
  · exact (c.2.2 (View.between (hi l).le (lo u).le a.2.1 c.2.1)).elim
  · exact l
  · exact (a.2.2 (View.between (hi l).le (lo t).le c.2.1 a.2.1)).elim

structure Flight (f : View) (A : α → Site R3) (i j : α)
    (Y : Fin b → R3) (B : Fin b → ℝ) : Prop where
  first : f.up (A i)
  last : f.up (A j)
  lo : ∀ t, f.Z ((A i).foot (Y t)) < B t ∧ f.Z ((A j).foot (Y t)) < B t
  hi : ∀ ⦃t u⦄, t < u → B t < f.Z ((A i).foot (Y u)) ∧ B t < f.Z ((A j).foot (Y u))

theorem Flight.orders (w : Flight f A i j Y B) (small : V.card ≤ 4) :
    Usually (4*(1+1)) (fun t => InOrder f A V i j (Y t) (B t)) := by
  unfold InOrder
  refine Usually.all small ?_
  intro c _
  have g := one_change f (A i) (A c) (Z:=fun t => f.Z ((A i).foot (Y t))) (B:=B)
    (fun t => (w.lo t).1) (fun _ _ l => (w.hi l).1)
  have v := one_change f (A c) (A j) (Z:=fun t => f.Z ((A j).foot (Y t))) (B:=B)
    (fun t => (w.lo t).2) (fun _ _ l => (w.hi l).2)
  refine (g.and v).imp ?_
  intro t h
  rw [View.dx,View.dx,f.at_foot w.first,f.at_foot w.last]
  exact ⟨fun d => sub_neg.mpr (h.1 d),fun d => sub_pos.mpr (h.2 d)⟩

structure Pass (f : View) (A : α → Site R3) (S : Finset α) (s : α → Bool) (i j : α)
    (Y : Fin b → R3) (B : Fin b → ℝ) : Prop where
  win : ∀ t, Win A S s i j (Y t)
  first : f.up (A i)
  last : f.up (A j)
  lo : ∀ t, f.Z ((A i).foot (Y t)) < B t ∧ f.Z ((A j).foot (Y t)) < B t
  hi : ∀ ⦃t u⦄, t < u → B t < f.Z ((A i).foot (Y u)) ∧ B t < f.Z ((A j).foot (Y u))

theorem Pass.flight (w : Pass f A S s i j Y B) : Flight f A i j Y B :=
  ⟨w.first,w.last,w.lo,w.hi⟩

def spoiled (n : ℕ) := 4*(1+1)+n

theorem Pass.draw (w : Pass f A S s i j Y B) (p : Paths n) (small : V.card ≤ 4)
    (sub : V ⊆ S) (u : i ∈ V) (v : j ∈ V) :
    Usually (spoiled n) (fun t => Draw f A V s i j (Y t) (B t)) := by
  have win (t) : Win A V s i j (Y t) :=
    ⟨u,v,(w.win t).diff,(w.win t).tie,fun _ m => (w.win t).strict _ (sub m),
      (w.win t).first,(w.win t).second⟩
  refine ((w.flight.orders small).and (returns p small f Y win)).imp ?_
  rintro t ⟨a,u,r,g⟩
  exact ⟨win t,w.first,w.last,a,joins w.first w.last g (w.lo t) (w.hi r)⟩

end
end Voronoi.LinearSlice
