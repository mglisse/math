import Voronoi.LinearSlice.Through

/-!
# Accounting for both kinds of rank comparison
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}

namespace PlaneCost

open Log.Cut.Overlap

theorem expand_slow (b : ℕ) {f : ℕ → ℕ} (a : Slow f) : Slow (fun q => expand b (f q)) :=
  (Slow.const _).add ((Slow.const _).mul ((Slow.const _).mul a))

theorem words_slow (b : ℕ) : Slow (wordCost b) :=
  ((Slow.const _).mul ((Slow.const _).mul
    (((Slow.const _).add ((Slow.log.add (Slow.const _)).mul (Slow.const _))).pow b))).mul
    (Slow.const _)

theorem side (m : ℕ) : Slow (Log.Sweep.sideCost m) := by
  let b := Log.Cut.Overlap.layers (Log.loss m)+1
  have p : Slow (Log.Cut.Overlap.cost b) :=
    (Slow.const _).mul (expand_slow b (expand_slow b (words_slow b)))
  exact (Slow.const _).mul (p.add p)

end PlaneCost

def need (n m : ℕ) := Reach.layers (Log.Sweep.poles m+1) (Plan.losses n)

def price (n m h : ℕ) :=
  Reach.price (Log.Sweep.poles m+1) (Plan.losses n) (Log.Sweep.sideCost m h) h

theorem slow (n m : ℕ) : Slow (price n m) := Reach.cheap _ _ (PlaneCost.side m)

variable [Fintype α] [DecidableEq α]

theorem across_all (p : Plan A b h) (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h) (many : need n m ≤ b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (gaps : ∀ ⦃a z⦄, a < z → R a < L z)
    (pass : ∀ ⦃i j⦄, F i j → p.Works V s i j)
    (occ : ∀ ⦃i j⦄, F i j → ∀ t, Log.Occurs A V s i j (p.X i j t) (L t) (R t))
    (inc : ∀ ⦃i j⦄, F i j → ∀ t, p.x t i < p.x t j) :
    Sparse univ F q (price n m h) := by
  have pos : 0 < b := (Nat.succ_pos _).trans_le many
  exact Reach.count (p.checks ⟨0,pos⟩ sk paths pass) (p.through codes sk size lr gaps pass occ)
    p.straight many lr (fun _ _ g t => p.lt.mpr (inc g t))

end
end Voronoi.LinearSlice
