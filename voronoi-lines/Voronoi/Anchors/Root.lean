import Voronoi.Anchors.Spatial
import Voronoi.Width.Marks

/-!
# The small ball at the root of a group
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c δ M ε s : ℝ} {N : R3}
variable {A : Finset R3} {f : Grid A} {g : Finset S.label → R3}

/-- The selected foot is small compared with *every* marked diameter in the family. -/
def Tiny (ε : ℝ) (S : Sample R3 χ) :=
  ∀ i ∈ S.M, ∃ x ∈ i, ∀ j ∈ S.M, ‖S.Q i x‖ ≤ ε*S.d j

theorem Tiny.sub {U} (t : Tiny ε S) (h : U ⊆ S.M) : Tiny ε (S.within U h) := by
  intro i hi
  obtain ⟨x,hx,e⟩ := t i (h hi)
  exact ⟨x,hx,fun j hj => e j (h hj)⟩

theorem Tiny.bound (t : Tiny ε S) (pe : ε ≤ 1) (hi : i ∈ S.M) (hx : x ∈ i) :
    ‖S.Q i x‖ ≤ 2*S.d i := by
  obtain ⟨y,hy,e⟩ := t i hi
  have b : dist (S.Q i x) (S.Q i y) ≤ S.d i := (S.s.mark _ hi).spread _ hx _ hy
  rw [dist_eq_norm] at b
  linarith only [norm_le_norm_sub_add (S.Q i x) (S.Q i y),b,e i hi,
    mul_le_mul_of_nonneg_right pe (S.positive_d i hi).le]

theorem Tiny.positioned (t : Tiny ε S) (pe : ε ≤ 1) : Positioned S := by
  intro i hi x hx
  linarith only [t.bound pe hi hx,S.positive_d i hi]

def Comparable (ε : ℝ) (S : Sample R3 χ) :=
  ∃ s : ℝ, ∀ i ∈ S.M, ε*S.d i < s ∧ s ≤ 256*S.d i

variable [Geometry χ]

theorem comparable (V : Motion χ) (P : Angles χ) (p : 0 < ε) :
    Feasible (χ:=χ) 0 (fun _ => Comparable ε) := by
  refine (Width.band_count V P).bands (256/ε) 2 (Slow.const 1) ?_
  rintro _ S ⟨s,a⟩
  refine ⟨S.d,S.positive_d,?_,fun _ _ h => represents h⟩
  intro A
  obtain ⟨i,hi⟩ := A.full 0
  obtain ⟨j,hj⟩ := A.full 1
  have b := A.gaps (show (0 : Fin 2) < 1 by decide) i hi j hj
  rw [div_mul_eq_mul_div,div_lt_iff₀ p] at b
  linarith only [b,(a i (A.sub _ hi)).2,(a j (A.sub _ hj)).1]

theorem root (V : Motion χ) (P : Angles χ) (p : 0 < ε)
    (next : Feasible (χ:=χ) 0 (fun _ => Tiny ε)) : Feasible (χ:=χ) 0 (fun _ => Root) := by
  let T (S : Sample R3 χ) := ∃ z, ∀ i ∈ S.M, ∃ x ∈ i, ∀ j ∈ S.M, dist (S.Q i x) z ≤ ε*S.d j
  have reduced : Feasible (χ:=χ) 0 (fun _ => T) := by
    refine next.normalize ?_
    rintro _ S ⟨z,t⟩
    apply S.represents_inUnits z one_pos
    intro i hi
    obtain ⟨x,hx,b⟩ := t i hi
    refine ⟨x,hx,?_⟩
    intro j hj
    rw [Sample.shift]
    change _ ≤ ε*(S.d j/1)
    rw [div_one]
    exact b j hj
  refine reduced.dichotomy (comparable V P p) ?_
  rintro _ S ⟨z,s,_,a⟩
  let f := fun i => decide (s ≤ ε*S.d i)
  refine ⟨f,?_⟩
  intro i _
  by_cases b : s ≤ ε*S.d i
  · refine .inl ⟨z,?_⟩
    intro l hl
    obtain ⟨_,m,d⟩ := (a l (mem_fiber.mp hl).1).2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    refine ⟨x,hx,?_⟩
    intro j hj
    exact d.trans (of_decide_eq_true ((mem_fiber.mp hj).2.trans (decide_eq_true b)))
  · refine .inr ⟨s,?_⟩
    intro j hj
    obtain ⟨m,e⟩ := mem_fiber.mp hj
    exact ⟨lt_of_not_ge (of_decide_eq_false (e.trans (decide_eq_false b))),(a j m).1⟩

theorem reduce (V : Motion χ) (P : Angles χ) (p : 0 < ε) (pe : ε ≤ 1) (big : 1 ≤ H)
    (next : Feasible (χ:=χ) 0 (fun _ S => Tiny ε S ∧ SmallDiameter H S)) :
    Feasible (χ:=χ) 1 (fun _ _ => True) :=
  position V (root V P p ((cutoff_with (T:=Tiny ε) V big next (fun _ _ h t => t.sub h)).mono
    fun _ _ t => ⟨t,t.positioned pe⟩))

end
end Voronoi.Anchors
