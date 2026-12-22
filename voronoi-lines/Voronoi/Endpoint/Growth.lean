import Voronoi.Endpoint.Cliques

/-!
# All losses in the paired-order bound are polynomial in the iterated logarithm
-/

namespace Voronoi.Endpoint.Growth

open Repetition Rounding
noncomputable section

variable {f g : ℕ → ℕ}

open Repetition.Small

theorem triple (p : Small f) : Small (fun h => f (3*h)) := by
  obtain ⟨k,e⟩ := p.bound
  refine ((log.add (const 5)).pow k).mono ?_
  intro h
  have t : 3*h ≤ 2^(Nat.log 2 h+3) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
    rw [pow_succ] at this
    rw [pow_add]
    omega
  have x := Nat.log_mono_right (b := 2) t
  rw [Nat.log_pow (by decide : 1 < 2)] at x
  exact (e _).trans (Nat.pow_le_pow_left (by omega) _)

theorem join (b : ℕ) (u : Small f) (v : Small g) :
    Small (fun h => Plot.joinCost b (f h) (g h)) :=
  u.add (v.mul ((const 1).add (u.mul (const b))))

theorem series (b k : ℕ) (u : Small f) :
    Small (fun h => Plot.series b (f h) k) := by
  induction k with
  | zero => exact u
  | succ k ih => exact join _ u ih

open Fork

theorem expense (D b : ℕ) (v : Small f) :
    Small (fun h => Fork.expense D b (f h) (3*h)) := by
  have m : Small (fun h => bits (3*h)) := triple (log.add (const 1))
  have p := triple (Small.price b)
  have d : Small (fun h => cutoff b (3*h)) := m.mul (const _)
  have q : Small (fun h => fixedCost D b (f h) (3*h)) :=
    (p.add ((p.mul v).mul (const 2))).mul (const _)
  have l : Small (fun h => Route.price D b (f h) (cutoff b (3*h)) (3*h)) :=
    (p.add ((p.mul v).mul ((const 2).add ((const 2).mul (d.add (const 1)))))).mul (const _)
  have w : Small (fun h => treeCost D b (f h) (cutoff b (3*h)) (3*h)) :=
    series _ _ (q.mul ((const 1).add l))
  have t : Small (fun h => fee b (f h) (cutoff b (3*h)) (3*h)) :=
    v.mul (((const 2).mul ((d.pow _).add (const 1))).mul
      (((m.add (const 1)).mul (const 6)).pow b))
  exact series _ _ (join _ t (series _ _ (join _ w w)))

theorem cost (D b : ℕ) (v : Small f) :
    Small (fun h => Grid.cost D b (f h) (3*h)) := by
  have z : Small (fun h => Grid.factor D b (f h) (3*h)) :=
    (const 1).add ((expense D b v).mul (const _))
  have x : Small (fun h => scale (Grid.factor D b (f h) (3*h))) :=
    ((const 4).mul z).add (const 4)
  have y := (const 3).mul ((const 2).mul ((const (D*2*2)).mul ((const 4).mul x)))
  exact ((const 16).mul z).mul ((y.add (const 1)).pow 2)

end
end Voronoi.Endpoint.Growth
