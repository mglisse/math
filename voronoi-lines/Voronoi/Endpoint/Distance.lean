import Voronoi.Endpoint.Growth

/-!
# Displacement from one reference event at each endpoint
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

def lengthAt (p : α → ι → E) (z : Tag α ι × Tag α ι) (i : ι) (a : Bool) :=
  dist (p (side a (labels z)) i) (p (side a (labels z)) (ref (side a z)))

def Witnessed (p : α → ι → E) (A : α × α → Finset ι) (R : Annuli b G₀)
    (z : Tag α ι × Tag α ι) : Prop :=
  (∃ i ∈ A (labels z), ∀ a, lengthAt p z i a ≤ R.core) ∧
  ∀ j, ∃ i ∈ A (labels z), ∀ a, lengthAt p z i a ∈ Set.Icc (R.lo j) (R.hi j)

def Geometric [Fintype α] [Fintype ι] (p : α → ι → E) (A : α × α → Finset ι)
    (L b C : ℕ) (G₀ : ℝ) :=
  ∀ H : Finset (Tag α ι × Tag α ι), Copies H L →
  ∀ R : Annuli b G₀, (∀ z ∈ H, Witnessed p A R z) → Cheap H C

omit [Nonempty ι] [LinearOrder ι] in
theorem Comparable.either (k : 1 ≤ K) (cmp : Comparable p A K)
    (x : i ∈ A e) (y : j ∈ A e) (a b : Bool) :
    dist (p (side b e) i) (p (side b e) j) ≤ K * dist (p (side a e) i) (p (side a e) j) := by
  by_cases q : a = b
  · subst b
    exact le_mul_of_one_le_left dist_nonneg k
  cases a <;> cases b
  · exact (q rfl).elim
  · exact cmp _ _ _ _ (.inr x) (.inr y)
  · exact cmp _ _ _ _ (.inl x) (.inl y)
  · exact (q rfl).elim

namespace Grid

variable (g : Grid p)

theorem close (w : g.track z t i) (a : Bool) :
    lengthAt p z i a ≤ 4*g.rad t := g.diameter (w a)

theorem covers [Fintype ι] (k : 1 ≤ K) (c : Comparable p A K) (o : 1 ≤ G₀)
    (u : i ∈ A (labels z)) (v : j ∈ A (labels z)) (w : g.track z s i)
    (a : Bool) (x : lengthAt p z j a ≤ G₀*(4*g.rad s)) :
    g.duo (labels z) s j ∈ g.box (K*G₀) (labels z) i (s+1) := by
  have d : dist (p (side a (labels z)) j) (p (side a (labels z)) i) ≤ 8*G₀*g.rad s := by
    have q := dist_triangle_right (p (side a (labels z)) j) (p (side a (labels z)) i)
      (p (side a (labels z)) (ref (side a z)))
    have y := g.close w a
    unfold lengthAt at x y
    nlinarith only [x,y,q,o,g.pos s]
  have r (b) := g.within_mark (x := side b (labels z)) (t := s) (K := K*G₀) (j := i)
    (i := j) ((Comparable.either k c v u a b).trans
      ((mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ K)).trans_eq (by ring)))
  exact mem_product.mpr ⟨r false,r true⟩

end Grid

end
end Voronoi.Endpoint
