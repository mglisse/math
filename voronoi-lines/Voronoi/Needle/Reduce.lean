import Voronoi.Needle.Split

/-!
# Reduction to a common cap and an arbitrarily large aspect ratio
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
variable {depth₀ : ℕ} {Λ : (ℕ → ℕ) → Prop} [Guard.Tally depth₀ Λ]
open Breadth Paths ShortPairs
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- Use a fixed lower bound A on Q. It may be chosen after all
constants for the different geometric tests. -/
def Base (c J A : ℝ) (S : Sample R3 χ) := Three S ∧ ∃ a t U,
  Group S c J a t ∧ Travel.Cap S U ∧ ∀ i ∈ S.M, A*a i ≤ 1

theorem Base.sub (u : Base c J A S) (j : I ⊆ S.M) : Base c J A (S.within I j) := by
  obtain ⟨d,a,t,U,g,b,l⟩ := u
  exact ⟨fun _ m => d _ (j m),a,t,U,g.sub j,⟨b.unit,fun _ m => b.near _ (j m)⟩,
    fun _ m => l _ (j m)⟩

theorem large (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound depth₀ (V.price V.need)) (pz : Agreement.Bound depth₀ P.labels)
    (h : 0 < A) (v : Guard.Bound (χ:=χ) (Base c J A) Λ) :
    Guard.Bound (χ:=χ) (Flight.Framed Three c J) Λ := by
  apply cut (all_breadths_at V P pv pz (by positivity : 0 < 1/A)) v
  rintro S ⟨d,a,t,U,g,b⟩
  refine ⟨fun i => A*a i ≤ 1,?_,fun I j l =>
    ⟨fun _ m => d _ (j m),a,t,U,g.sub j,⟨b.unit,fun _ m => b.near _ (j m)⟩,l⟩⟩
  intro I j l i m
  have y : 1/A ≤ a i := (div_le_iff₀' h).mpr (le_of_not_ge (l i m))
  obtain ⟨x,q,z,r,f⟩ := (g.band _ (j m)).1
  rw [one_mul] at f
  exact ⟨x,q,z,r,(mul_le_mul_of_nonneg_right y (S.positive_d _ (j m)).le).trans f⟩

def Last (n : ℕ) (K c J A : ℝ) (S : Sample R3 χ) :=
  Base c J A S ∧ Hard n K S

theorem Last.sub (u : Last n K c J A S) (j : I ⊆ S.M) : Last n K c J A (S.within I j) :=
  ⟨u.1.sub j,u.2.sub j⟩

include depth₀ in
theorem filter (p : 1 ≤ n) (w : 1 ≤ K) (b : Guard.Bound (χ:=χ) (Last n K c J A) Λ) :
    Guard.Bound (χ:=χ) (Base c J A) Λ := by
  let L (S : Sample R3 χ) := Base c J A S ∧ ∀ i ∈ S.M, Short n S i
  let T (S : Sample R3 χ) := L S ∧ ∀ i ∈ S.M, Close n S i
  have a : Guard.Bound (χ:=χ) T Λ := by
    apply cut (Soft.count_at depth₀ w) b
    intro S v
    refine ⟨fun i => ¬Soft.Large S K i,?_,?_⟩
    · intro I j z i m
      have t := v.1.1.1 i (j m)
      exact ⟨not_not.mp (z i m),fun q => (by omega : False).elim⟩
    intro I j z
    exact ⟨v.1.1.sub j,fun _ m => v.1.1.1 _ (j m),
      fun _ m => ⟨(v.1.2 _ (j m)).sub j m,(v.2 _ (j m)).sub j m,z _ m⟩⟩
  have d : Guard.Bound (χ:=χ) L Λ := by
    apply cut (gaps depth₀ p) a
    intro S v
    refine ⟨Close n S,?_,fun I j l => ⟨⟨v.1.sub j,fun _ m => (v.2 _ (j m)).sub j m⟩,
      fun _ m => (l _ m).sub j m⟩⟩
    intro I j l i m
    refine ⟨v.1.1 _ (j m),?_⟩
    intro x y g u
    right
    by_contra z
    exact l _ m ⟨x,y,⟨j m,g.left,g.right,g.ne⟩,u,z⟩
  apply cut (lengths depth₀ n) d
  intro S v
  refine ⟨Short n S,?_,fun I j l => ⟨v.sub j,fun _ m => (l _ m).sub j m⟩⟩
  intro I j l i m
  refine ⟨v.1 _ (j m),?_⟩
  intro x y g u
  exact le_of_not_gt fun z => l _ m ⟨x,y,⟨j m,g.left,g.right,g.ne⟩,u,z⟩

theorem reduce (V : Motion χ)
    (pv : Agreement.Bound depth₀ (V.price V.need)) (pz : Agreement.Bound depth₀ P.labels)
    (p : Rising.Units P c ε η J 1)
    (a : 0 < A) (k : 1 ≤ K) (l : 1 ≤ n) (b : Guard.Bound (χ:=χ) (Last n K c J A) Λ) :
    Guard.Bound (χ:=χ) Needle.Three Λ := by
  obtain ⟨B,u,z,w⟩ := Flight.reduce_cost_at V P pv pz p.toSetup
  obtain ⟨f,s,h⟩ := large V P pv pz a (filter l k b)
  exact ⟨_,Guard.Tally.times (Guard.Tally.plus (Guard.Tally.times s B) (Guard.Tally.basic z)) 2,w (f:=f) Three.stable h⟩

end
end Voronoi.Needle
