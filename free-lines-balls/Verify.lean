import Explicit
import Ordered

/-!
Independent statement of the lower bound. Apart from the proof terms,
the definitions and theorem statements below use only Lean and Mathlib.
-/

noncomputable section
namespace CheckFreeLines

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev Line := AffineSubspace ℝ R3
abbrev Coordinates := ℝ × ℝ × ℝ × ℝ
abbrev Four (ι : Type) := ι × ι × ι × ι

/-- The line through (0,u,t) in direction (1,w,v). -/
def line (z : Coordinates) : Line :=
  AffineSubspace.mk' (!₂[0,z.1,z.2.2.1] : R3)
    (ℝ ∙ (!₂[1,z.2.1,z.2.2.2] : R3))

def excess (x : R3) (z : Coordinates) :=
  Metric.infDist x (line z : Set R3)^2 - 1

variable {ι : Type}

def labels (q : Four ι) := [q.1,q.2.1,q.2.2.1,q.2.2.2]

def values (P : ι → R3) (q : Four ι) (y : Coordinates) : Coordinates :=
  (excess (P q.1) y, excess (P q.2.1) y, excess (P q.2.2.1) y, excess (P q.2.2.2) y)

def vertex (P : ι → R3) (L : Line) :=
  Module.finrank ℝ L.direction = 1 ∧
  ∃ (z : Coordinates) (q : Four ι), L = line z ∧ (labels q).Nodup ∧
    (∀ i ∈ labels q, Metric.infDist (P i) (L : Set R3) = 1) ∧
    (∀ i ∉ labels q, 1 < Metric.infDist (P i) (L : Set R3)) ∧
    Function.Injective (fderiv ℝ (values P q) z)

/-- The free set is locally a closed orthant, with an isolated fourfold
contact. Here ≤ is the product order on the four coordinates. -/
def corner (P : ι → R3) (L : Line) :=
  ∃ (l : Coordinates) (q : Four ι) (φ : OpenPartialHomeomorph Coordinates Coordinates),
    L = line l ∧ (labels q).Nodup ∧ l ∈ φ.source ∧ φ l = 0 ∧
    ∀ z ∈ φ.source, φ z = values P q z ∧
      (∀ i ∉ labels q, 1 < Metric.infDist (P i) (line z : Set R3)) ∧
      ((∀ i, 1 ≤ Metric.infDist (P i) (line z : Set R3)) ↔ 0 ≤ φ z) ∧
      ((∀ i ∈ labels q, Metric.infDist (P i) (line z : Set R3) = 1) ↔ z = l)

/-- An open set of arbitrarily well-separated configurations with many
distinct free transverse fourfold tangents. -/
theorem many_free_lines (n : ℕ) (hn : 4 ≤ n) (D : ℝ) :
    ∃ U : Set (Fin n → R3), IsOpen U ∧ U.Nonempty ∧ ∀ P ∈ U,
      (∀ i j, i ≠ j → max D 2 < dist (P i) (P j)) ∧
      ∃ S : Finset Line, S.card = 4 * ((n-1)/3) * (n/3) * ((n+1)/3) ∧
        ∀ L ∈ S, vertex P L :=
  FreeLines.cubic n hn D

def permute (e : Equiv.Perm (Fin 3)) (p : R3) : R3 :=
  WithLp.toLp 2 (fun i => p (e i))

def orderedCount (n : ℕ) :=
  let m := 2*n/3
  2*(n-1-m)*m*(m-1)

/-- Every pair of off-axis balls participates. A single additional line
meets all n interiors in this configuration. -/
theorem ordered_generic_corners (n : ℕ) (hn : 4 ≤ n) (D : ℝ) :
    ∃ P : Fin n → R3,
      (AlgebraicIndependent ℚ fun x : Fin n × Fin 3 => P x.1 x.2) ∧
      (∀ (r : ℕ) (q : Fin r ↪ Fin n),
        (∀ L : Line, Module.finrank ℝ L.direction = 1 →
          (∀ i, Metric.infDist (P (q i)) (L : Set R3) = 1) → r ≤ 4) ∧
        ∀ (e : Equiv.Perm (Fin 3)) (z : Coordinates),
          (∀ i, Metric.infDist (permute e (P (q i))) (line z : Set R3) = 1) →
          Function.Surjective (fderiv ℝ (fun y i => excess (permute e (P (q i))) y) z)) ∧
      (∀ i j, i ≠ j → max D 2 < dist (P i) (P j)) ∧
      (∃ T : Line, Module.finrank ℝ T.direction = 1 ∧
        ∀ i, Metric.infDist (P i) (T : Set R3) < 1) ∧
      ∃ S : Finset Line, S.card = orderedCount n ∧ ∀ L ∈ S, vertex P L ∧ corner P L :=
  FreeLines.Ordered.generic_cubic n hn D

theorem ordered_coefficient (n : ℕ) : 8*(n-3)^3 ≤ 27 * orderedCount n :=
  FreeLines.Ordered.leading_coefficient n

theorem ordered_estimate (n : ℕ) (hn : 4 ≤ n) : n^3 ≤ 16 * orderedCount n :=
  FreeLines.Ordered.cubic_rate n hn

open Filter
open scoped Topology

/-- Coordinates of the ordered version. Both conclusions persist under small
arbitrary perturbations. The finite indices below start at zero. -/
def orderedCenters (b m : ℕ) (L s : ℝ) : Fin (b+1) ⊕ Fin m → R3
  | .inl k => !₂[L * k.val, 0, 0]
  | .inr i =>
    let p : ℝ := 4 * (i.val : ℝ) + 4
    let a := s^(m+1)
    !₂[(s^(i.val+1))⁻¹, 2-a^2*(p^2+1), 2*a*p]

theorem ordered_coordinates (b m : ℕ) (L D : ℝ) (hL : 0 < L) (hD : D < L) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ P in 𝓝 (orderedCenters b m L s),
      ((∀ i j, i ≠ j → D < dist (P i) (P j)) ∧
        ∃ S : Finset Line, S.card = 2*b*m*(m-1) ∧ ∀ l ∈ S, vertex P l) ∧
      ∃ T : Line, Module.finrank ℝ T.direction = 1 ∧
        ∀ i, Metric.infDist (P i) (T : Set R3) < 1 :=
  FreeLines.Ordered.valid hL hD b m

/-- The same count is achieved with algebraically independent coordinates,
no fivefold tangencies in *any* direction, and full rank at every common
tangency in every graph chart. The listed lines are actual local corners. -/
theorem many_generic_corners (n : ℕ) (hn : 4 ≤ n) (D : ℝ) :
    ∃ P : Fin n → R3,
      (AlgebraicIndependent ℚ fun x : Fin n × Fin 3 => P x.1 x.2) ∧
      (∀ (r : ℕ) (q : Fin r ↪ Fin n),
        (∀ L : Line, Module.finrank ℝ L.direction = 1 →
          (∀ i, Metric.infDist (P (q i)) (L : Set R3) = 1) → r ≤ 4) ∧
        ∀ (e : Equiv.Perm (Fin 3)) (z : Coordinates),
          (∀ i, Metric.infDist (permute e (P (q i))) (line z : Set R3) = 1) →
          Function.Surjective (fderiv ℝ (fun y i => excess (permute e (P (q i))) y) z)) ∧
      (∀ i j, i ≠ j → max D 2 < dist (P i) (P j)) ∧
      ∃ S : Finset Line, S.card = 4 * ((n-1)/3) * (n/3) * ((n+1)/3) ∧
        ∀ L ∈ S, vertex P L ∧ corner P L :=
  FreeLines.generic_cubic n hn D

theorem cubic_estimate (n : ℕ) (hn : 4 ≤ n) :
    n^3 ≤ 16 * (4 * ((n-1)/3) * (n/3) * ((n+1)/3)) :=
  FreeLines.cubic_rate n hn

theorem leading_coefficient (n : ℕ) :
    4 * (n-3) * (n-2) * (n-1) ≤ 27 * (4 * ((n-1)/3) * (n/3) * ((n+1)/3)) :=
  FreeLines.cubic_coefficient n

/-- Near, axial and far centers in the two appendices. Indices of the
finite types start at zero. -/
def centers (a b c : ℕ) (L s : ℝ) : Fin a ⊕ Fin (b+1) ⊕ Fin c → R3
  | .inl i =>
    let p : ℝ := 4 * (i.val : ℝ) + 4
    !₂[-(L * i.val + L), 2 - s^2*(p^2+1), 2*s*p]
  | .inr (.inl k) => !₂[L * k.val, 0, 0]
  | .inr (.inr j) => !₂[1/s^2, 1, L * j.val + L]

theorem explicit_coordinates (a b c : ℕ) (ha : 0 < a) (L D : ℝ) (hL : 4 ≤ L)
    (hD : D < L) :
    let M := L * (max a (max b c) : ℕ)
    let P := centers a b c L (1 / (100*M^2))
    (∀ i j, i ≠ j → D < dist (P i) (P j)) ∧
    ∃ S : Finset Line, S.card = 4*a*b*c ∧ ∀ l ∈ S, vertex P l :=
  FreeLines.Explicit.at_parameter ha b c hL hD

#print axioms many_free_lines
#print axioms many_generic_corners
#print axioms cubic_estimate
#print axioms leading_coefficient
#print axioms explicit_coordinates
#print axioms ordered_generic_corners
#print axioms ordered_coefficient
#print axioms ordered_estimate
#print axioms ordered_coordinates

end CheckFreeLines
