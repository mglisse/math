import Voronoi.Endpoint.Distance

/-!
# From many split depths in a common block to a distant occurrence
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
open Exponent.Count
variable [Nonempty ι] {G₀ : ℝ} {M : Finset ℕ}

namespace Grid

variable (g : Grid p)

theorem witness [Fintype ι] (k : 1 ≤ K) (c : Comparable p A K) (o : 1 ≤ G₀)
    (pack : Packing E (8*(K*G₀)+2) D)
    (u : i ∈ A (labels z)) (w : g.track z s i)
    (many : (D*2)^2 < M.card) (m : ∀ r ∈ M, s < r ∧ r ≤ t ∧ g.mark A z r) :
    ∃ j ∈ A (labels z), ∀ a, lengthAt p z j a ∈ Set.Icc (G₀*(4*g.rad s)) (4*g.rad t) := by
  by_contra x
  apply many.not_ge
  refine le_trans (g.distinct_cells (s := s) (i := i) (e := labels z) ?_)
    (g.box_card pack (labels z) i (s+1))
  intro r mr
  obtain ⟨l,h,b⟩ := m r mr
  obtain ⟨j,v,e,q⟩ := g.discard b (g.tracks w l.le)
  refine ⟨l,j,q,?_⟩
  have far : ¬ ∀ a, G₀*(4*g.rad s) ≤ lengthAt p z j a :=
    fun d => x ⟨j,v,fun a => ⟨d a,g.close (g.tracks e h) a⟩⟩
  obtain ⟨a,e⟩ := not_forall.mp far
  exact g.covers k c o u v w a (le_of_not_ge e)

def enough (D : ℕ) := (D*2)^2+1

def required (D b : ℕ) := b*enough D + 1

omit [Nonempty ι] in
theorem enough_pos (D : ℕ) : 0 < enough D := Nat.succ_pos _

omit [Nonempty ι] in
theorem required_two (D : ℕ) (h : 0 < b) : 2 ≤ required D b :=
  Nat.succ_le_succ (Nat.mul_pos h (enough_pos D))

end Grid

end
end Voronoi.Endpoint
