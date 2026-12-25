import Voronoi.ThomCuts.Tags

/-!
# Selecting a union of sign intervals from an arbitrary subset
-/

namespace Voronoi.ThomCuts

open Finset RealAlgebra RealAlgebra.Context Polynomial
open scoped Classical
noncomputable section

variable {A B W R : Type*} [CommRing R] {D : Context B W R}
variable {t x y : B → W → ℝ} {S : Set ℝ} {u z : ℝ} {m n : ℕ}

abbrev Ring2 (A : Type*) := Polynomial ((A → ℝ)[X])

abbrev Index {K : Type*} (U : Finset K) := Fin (Fintype.card (U → Bool × Bool))

def tag (U : Finset (Ring2 A)) (a : A) (t z : ℝ) : Index U :=
  RealAlgebra.code U ((line A).next.read a (t,z))

def zone (U : Finset (Ring2 A)) (a : A) (J : Set (Index U)) (t : ℝ) : Set ℝ :=
  {z | tag U a t z ∈ J}

def boundary (U : Finset (Ring2 A)) (a : A) (J : Set (Index U)) (t : ℝ) :=
  tip (zone U a J t)

def Separates (P : ℝ → Prop) (S : Set ℝ) (u : ℝ) :=
  ∀ y, ¬P y → (∀ x ∈ S, x < y) → ∀ x ∈ S, x ≤ u ∧ u ≤ y

theorem separate (U : Finset (Ring2 A)) (P : A → ℝ → ℝ → Prop)
    (keep : ∀ a t x y, Agrees U ((line A).next.read a (t,x))
      ((line A).next.read a (t,y)) → P a t x → P a t y)
    (a : A) (t : ℝ) (S : Set ℝ) (sub : ∀ x ∈ S, P a t x) :
    ∃ J, Separates (P a t) S (boundary (enrich U) a J t) := by
  let V := enrich U
  let J := tag V a t '' S
  refine ⟨J,?_⟩
  intro y bad larger x m
  have inside : x ∈ zone V a J t := Set.mem_image_of_mem _ m
  refine between inside ?_
  rintro z ⟨w,l,eq⟩
  by_contra! h
  have d : y ∈ Set.uIcc w z :=
    Set.mem_uIcc.mpr (.inl ⟨(larger w l).le,h.le⟩)
  have e : Agrees V (up ((line A).read a t) w) (up ((line A).read a t) z) :=
    code_eq (U:=V) eq
  exact bad (keep a t w y ((convex_signs (enrich_closed U) e d).mono
    (enrich_contains U)) (sub w l))

end
end Voronoi.ThomCuts
