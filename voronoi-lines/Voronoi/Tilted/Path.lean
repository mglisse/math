import Voronoi.Tilted.Location

/-!
# Observing long and short chords at different nodes
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p₀ q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}

/-- No hypothesis on the angle or width of the short chord is needed
to choose these paths. -/
structure Routes (S : Sample R3 χ) (a t : Finset S.label → ℝ) : Prop
    extends Measurements S a t where
  size3 : ∀ ⦃i⦄, i ∈ S.M → i.card = 3
  some_short : ∀ ⦃i⦄, i ∈ S.M → ∃ x y, S.Hit i x y ∧ ShortAt S i x y

theorem Data.routes (p : Data S a t) : Routes S a t :=
  ⟨p.toMeasurements,p.size3,p.some_short⟩

def start (t : Finset S.label → ℝ) (i : Finset S.label) := 10^25*t i

def scale (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  if ShortAt S i x y then length S i x y else S.d i

theorem plan (p : Routes S a t) : Powers.Plan S (start t) (scale S) t := by
  refine ⟨fun _ _ => le_rfl,?_,?_,?_⟩
  · intro i x y e
    unfold scale
    split
    · exact Aspect.span e.mem e.left e.right
    exact le_rfl
  · intro i x y
    rw [scale,scale,ShortAt,ShortAt,length_comm]
  intro i j x y e g _ far
  unfold scale ShortAt start at far
  split at far
  · linarith only [far,diameter_le p.toMeasurements e.mem,p.pt _ e.mem]
  next b => linarith only [far,b,diameter_le p.toMeasurements e.mem,p.pt _ e.mem]

structure Track (S : Sample R3 χ) (t : Finset S.label → ℝ)
    (i : Finset S.label) (p₀ q₀ : Node f) : Prop where
  scan : Scan S (start t) (scale S) i p₀ q₀
  localize : ∀ ⦃Z : Node f⦄, p₀ ≤ Z → Z ≤ q₀ → Located S t Z.center Z.radius i

theorem trail (p : Routes S a t) (e : S.Hit i x y) (l : ShortAt S i x y)
    (w : p₀ ≤ q₀) (h : ∀ v ∈ i, p₀.Near 32 (start t i) (S.Q i v))
    (mid : p₀ ≤ Z₀) (last : Z₀ ≤ q₀) (g : ∀ v ∈ i, Z₀.Near 32 (S.d i) (S.Q i v))
    (bottom : ∀ z, z = x ∨ z = y → q₀.Near 32 (length S i x y) (S.Q i z)) :
    Track S t i p₀ q₀ := by
  refine ⟨⟨w,h,?_⟩,?_⟩
  · intro u v k
    unfold scale
    split
    next b =>
      refine ⟨q₀,w,le_rfl,k,le_rfl,?_⟩
      rcases Powers.unique (p.size3 e.mem) e k l b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact bottom
      rw [length_comm]
      exact fun _ d => bottom _ d.symm
    exact ⟨Z₀,mid,last,k,Aspect.span e.mem k.left k.right,fun _ n => g _ (k.mem_of n)⟩
  intro Z left right
  refine ⟨e.mem,Z.pos,(f.grow left.1).trans (h _ e.left).1,?_⟩
  rintro u ⟨v,k,b⟩
  have n : u = x ∨ u = y := by
    rcases Powers.unique (p.size3 e.mem) e k l b with d|d
    · exact .inl d.1
    exact .inr d.1
  have near : dist Z.center q₀.center ≤ 2*Z.radius := Node.close right
  have r : q₀.radius ≤ Z.radius := f.grow right.1
  have d := bottom _ n
  linarith only [r,near,d.2.1,d.2.2,dist_triangle_right Z.center (S.Q i u) q₀.center]

end
end Voronoi.Tilted
