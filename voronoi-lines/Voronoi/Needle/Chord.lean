import Voronoi.Needle.Reduce

/-!
# One short pair and the choice of its first contact
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

open Powers

/-- All short chords in the failures of the old estimates agree.
Write a for the ratio of the maximum width to the diameter. -/
theorem failures (u : Hard n K S) (p : Measurements S a t) (h : S.Hit i x y)
    (l : ShortAt S i x y) :
    (2/a i)^n*length S i x y < S.d i ∧
    (2/a i)^n*Bundle.gap (S.L x).u (S.L y).u < 1 := by
  obtain ⟨⟨x₀,y₀,w,b,g⟩,⟨x₁,y₁,s,r,f⟩,_⟩ := u.2 i h.mem
  have v := u.1 _ h.mem
  have eq : 2*S.d i/Visits.width S i i = 2/a i := by
    rw [Tilted.measured p h.mem]
    exact mul_div_mul_right _ _ (S.positive_d _ h.mem).ne'
  rw [eq] at g
  rw [Tilted.Open,eq] at f
  constructor
  · rcases Powers.unique v h w l b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g
    rwa [length_comm]
  apply lt_of_not_ge
  rcases Powers.unique v h s l r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f
  rwa [Powers.symmetry]

/-- Orient the short chord from an endpoint at which the distance
to the other line equals the larger of the two transverse widths. -/
structure Chord (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (n : ℕ) (K : ℝ) (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  short : ShortAt S i x y
  first : Soft.size S i x y = Powers.width S i x y
  length : (2/a i)^n*ShortPairs.length S i x y < S.d i
  gap : (2/a i)^n*Chords.slope S x y < 1
  width : K*Powers.width S i x y < a i*ShortPairs.length S i x y ∨
    K*Powers.width S i x y < Chords.slope S x y*S.d i

theorem Chord.sub (u : Chord S a n K i x y) (j : I ⊆ S.M) (m : i ∈ I) :
    Chord (S.within I j) a n K i x y :=
  ⟨⟨m,u.hit.left,u.hit.right,u.hit.ne⟩,u.short,u.first,u.length,u.gap,u.width⟩

theorem Chord.orient (u : Hard n K S) (p : Group S c J a t) (sm : c ≤ 1/2)
    (h : S.Hit i x y) (l : ShortAt S i x y)
    (first : Soft.size S i x y = Powers.width S i x y)
    (poor : K*Powers.width S i x y < a i*ShortPairs.length S i x y ∨
      K*Powers.width S i x y < Chords.slope S x y*S.d i) : Chord S a n K i x y := by
  obtain ⟨d,w⟩ := failures u p.toMeasurements h l
  have b : Chords.slope S x y ≤ 1/2 :=
    (p.dir _ h.mem _ h.right _ h.mem _ h.left).trans sm
  rw [Powers.symmetry,Soft.gap_eq b] at w
  exact ⟨h,l,first,d,w,poor⟩

end
end Voronoi.Needle
