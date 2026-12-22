import Voronoi.Stations.Relative
import Voronoi.Stations.Trials

/-!
# Two lines cannot straddle the same normal on four separated station ranges
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

variable {G : Set ℝ}

/-- The line in the second role sees first normals on both sides
of the reference normal in the same range of stations. -/
structure Straddle (S : Sample R3 χ) (b : Frame R3) (s : ℝ)
    (G : Set ℝ) (N : R3) (y : S.label) : Prop where
  high : ∃ i x, Far S s i x y ∧ pos S i y ∈ G ∧
    Relative S b i x y N ∧ 0 < inner ℝ (normal S i x-N) b.e
  low : ∃ i x, Far S s i x y ∧ pos S i y ∈ G ∧
    Relative S b i x y N ∧ inner ℝ (normal S i x-N) b.e < 0

def component (S : Sample R3 χ) (N : R3) (y z : S.label) (T : ℝ) :=
  inner ℝ N (chord (S.L y) (S.L z) T)

theorem Straddle.reject (g : Caps S b) (near : ‖N-b.T‖ ≤ 1/100000000)
    (ne : y ≠ z) (u : Straddle S b s G N y) (v : Straddle S b s G N z)
    (w : ∀ T ∈ G, Dominant (S.L y) (S.L z) T)
    (h : ∀ T ∈ G, 0 ≤ component S N y z T)
    (a : Fixed G (component S b.e y z)) : False := by
  obtain ⟨j,l,p,_⟩ := v.high
  have t := g.direction _ p.hit.mem _ p.hit.right
  have f ⦃i x⦄ (e : Far S s i x y) (m : pos S i y ∈ G) (r : Relative S b i x y N) :
      inner ℝ (normal S i x-N) b.e * component S b.e y z (pos S i y) < 0 := by
    rw [component,real_inner_comm _ b.e]
    exact e.opposite g near r.direction r.narrow ne p.off t (w _ m) (h _ m)
  rcases a with a|a
  · obtain ⟨i,x,e,m,r,l⟩ := u.high
    exact (f e m r).not_ge (mul_nonneg l.le (a _ m))
  obtain ⟨i,x,e,m,r,l⟩ := u.low
  exact (f e m r).not_ge (mul_nonneg_of_nonpos_of_nonpos l.le (a _ m))

theorem unique (g : Caps S b) (near : ‖N-b.T‖ ≤ 1/100000000)
    (L : Fin 4 → Set ℝ) (o : ∀ ⦃i j⦄, i < j → Ordered (L i) (L j))
    (u : ∀ i, Straddle S b s (L i) N y)
    (v : ∀ i, Straddle S b s (L i) N z) : y = z := by
  by_contra ne
  obtain ⟨i,d,c,a⟩ := choose_trial L o N b.e (S.L y) (S.L z)
  rcases c with h|h
  · exact (u i).reject g near ne (v i) d h a
  refine (v i).reject g near (Ne.symm ne) (u i) (fun _ m => (d _ m).symm) ?_ ?_
  · intro T m
    rw [component,chord_rev,inner_neg_right]
    exact neg_nonneg.mpr (h T m)
  rcases a with a|a
  · right
    intro T m
    rw [component,chord_rev,inner_neg_right]
    exact neg_nonpos.mpr (a T m)
  left
  intro T m
  rw [component,chord_rev,inner_neg_right]
  exact neg_nonneg.mpr (a T m)

end
end Voronoi.Stations
