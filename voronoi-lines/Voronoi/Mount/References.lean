import Voronoi.Mount.Inside

/-!
# Adjacent pairs start near a common reference point
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [MetricSpace E] {u v : Time S}

namespace Base
variable (p : Base S E)

theorem toward (h : lengthAt p.place e u a ≤ R) :
    dist (p.atMark u) (p.atMark (ref (side a e))) ≤ R :=
  (p.low (side a (labels e)) _ _).trans h

theorem incident {t : Edge S → Time S}
    (h : ∀ e ∈ H, ∀ a, lengthAt p.place e (t e) a ≤ R) :
    ContactOrder.incident H (p.atMark ∘ t) (2*R) := by
  intro a e m z l eq
  have x := p.toward (h _ m a)
  rw [eq] at x
  rw [two_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add x (p.toward (h _ l a)))

theorem observe {A : Annuli m (16*K)} (o : 1 ≤ K)
    (base : lengthAt p.place e u a ≤ A.core) (near : dist (p.atMark u) (p.key i) ≤ A.core)
    {k : Fin m} (big : p.R ≤ A.lo k)
    (next : lengthAt p.place e v a ∈ Set.Icc (A.lo k) (A.hi k)) :
    dist (p.atMark v) (p.key i) ∈ Set.Icc ((enlarge o A).lo k) ((enlarge o A).hi k) := by
  let t := p.atMark (ref (side a e))
  have d : dist t (p.key i) ≤ 2*A.core := by
    rw [two_mul]
    exact (dist_triangle_left _ _ _).trans (add_le_add (p.toward base) near)
  have x : dist (p.atMark v) t ∈ Set.Icc (A.lo k) (A.hi k) := by
    have e₀ : lengthAt p.place e v a = dist (p.atMark v) t := p.large (big.trans next.1)
    rw [←e₀]
    exact next
  have l : 4*A.core ≤ A.lo k := by
    linarith only [A.near k,A.core_pos,mul_le_mul_of_nonneg_right o A.core_pos.le]
  change A.lo k / 2 ≤ _ ∧ _ ≤ 6*A.hi k
  constructor
  · linarith only [x.1,d,l,dist_triangle_right (p.atMark v) t (p.key i)]
  linarith only [x.2,d,l,A.valid k,A.lo_pos k,dist_triangle (p.atMark v) t (p.key i)]

end Base

end
end Voronoi.Mount
