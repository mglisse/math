import Voronoi.LinearSlice.Layers

/-!
# Certifying the rank comparison on pairs of edges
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

structure Plan (A : α → Site R3) (b h : ℕ) [Fintype α] where
  f : View
  H : Fin b → ℝ
  inc : StrictMono H
  X : α → α → Fin b → R3
  cap : Fintype.card α ≤ 2^h
  apart : ∀ t, Function.Injective (fun i => (f.loc (A i) (H t)).re)

namespace Plan

variable [Fintype α] (p : Plan A b h)

def x (t : Fin b) (i : α) := (p.f.loc (A i) (p.H t)).re
def xs (t : Fin b) := Finset.univ.image (p.x t)

theorem mem (t : Fin b) (i : α) : p.x t i ∈ p.xs t := Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem small (t : Fin b) : (p.xs t).card ≤ 2^h :=
  (card_image_le.trans (card_univ.le)).trans p.cap

def scene (t : Fin b) : Scene α h where
  r i := Ordered.rank (p.xs t) (p.x t i)
  cap i := (Ordered.rank_lt (p.mem t i)).trans_le (p.small t)
  inj := fun i j e => p.apart t (Ordered.rank_inj (p.mem t i) (p.mem t j) e)
  side i j := sign p.f A i j (p.X i j t)

theorem lt {t : Fin b} :
    (p.scene t).r i < (p.scene t).r j ↔ p.x t i < p.x t j :=
  Ordered.rank_order (p.mem t i) (p.mem t j)

theorem straight : Straight p.scene :=
  fun _ _ _ a b _ _ l r => p.lt.mpr
    (View.between (p.inc.monotone a) (p.inc.monotone b) (p.lt.mp l) (p.lt.mp r))

def Works (S : Finset α) (s : α → Bool) (i j : α) :=
  Pass p.f A S s i j (p.X i j) p.H

def losses (n : ℕ) := spoiled n+spoiled n

theorem checks {F : α → α → Prop} (t₀ : Fin b) (sk : Skew A) (paths : Paths n)
    (w : ∀ ⦃i j⦄, F i j → p.Works V s i j) :
    Checks p.scene F (losses n) := by
  intro i j c d a b
  let T : Finset α := {i,j,c,d}
  have cap : T.card ≤ 4 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)) _)
  have sub : T ⊆ V := insert_subset ((w a).win t₀).left
    (insert_subset ((w a).win t₀).right (insert_subset ((w b).win t₀).left
      (singleton_subset_iff.mpr ((w b).win t₀).right)))
  have g := (w a).draw paths cap sub (by simp [T]) (by simp [T])
  have t := (w b).draw paths cap sub (by simp [T]) (by simp [T])
  refine (g.and t).imp ?_
  rintro t ⟨u,v⟩
  exact ⟨fun a b c => inside sk u v (p.lt.mp a) (p.lt.mp b) (p.lt.mp c),
    fun a b c => across sk u v (p.lt.mp a) (p.lt.mp b) (p.lt.mp c)⟩

end Plan

end
end Voronoi.LinearSlice
