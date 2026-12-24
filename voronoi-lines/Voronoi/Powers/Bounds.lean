import Voronoi.Powers.Scale
import Voronoi.Soft.Face
import Voronoi.Clusters.Shift
import Voronoi.Flight.Filter

/-!
# Local comparisons with one choice of index at a mark
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

open ShortPairs

def width (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  max ‖side S i x y‖ ‖side S i y x‖

def top (S : Sample R3 χ) (m : ℕ) (b : Finset S.label → ℕ) (i : Finset S.label) :=
  stretch m (b i)*S.d i

/-- Each subset with at least three labels has small width relative
to its own diameter. For a repeated pair either the later width is
small relative to the chord itself or the earlier angle is large. -/
structure Bounds (S : Sample R3 χ) (m : ℕ) (b : Finset S.label → ℕ) : Prop where
  wide : ∀ ⦃i x y⦄, S.Hit i x y → S.d i ≤ ceiling (b i+m)*width S i x y
  thin : ∀ i ∈ S.M, ∀ T ⊆ i, 3 ≤ T.card → ∀ x ∈ T, ∀ y ∈ T,
    ∃ u ∈ T, ∃ v ∈ T, ceiling (b i)*‖side S i x y‖ ≤ 2*length S i u v
  again : ∀ ⦃i j x y⦄, S.Hit i x y → S.Hit j x y →
    ceiling (b j)*width S j x y ≤ 2*length S j x y ∨
    1 ≤ ceiling (b i+m)*Bundle.gap (S.L x).u (S.L y).u

def Law (m : ℕ) (S : Sample R3 χ) := ∃ b, Bounds S m b

theorem Bounds.sub (h : Bounds S m b₀') {I : Finset (Finset S.label)} (sub : I ⊆ S.M) :
    Bounds (S.within I sub) m b₀' :=
  ⟨fun _ _ _ l => h.wide ⟨sub l.mem,l.left,l.right,l.ne⟩,
    fun i mi => h.thin i (sub mi),fun _ _ _ _ f g =>
      h.again ⟨sub f.mem,f.left,f.right,f.ne⟩ ⟨sub g.mem,g.left,g.right,g.ne⟩⟩

theorem stable (m : ℕ) : Flight.Stable (χ:=χ) (Law m) := by
  constructor
  · rintro S ⟨b,h⟩ I sub
    exact ⟨b,h.sub sub⟩
  rintro S ⟨b,h⟩ N
  refine ⟨b,?_,?_,?_⟩
  · intro i x y l
    rw [width,Clusters.side_face,Clusters.side_face]
    exact h.wide ⟨l.mem,l.left,l.right,l.ne⟩
  · intro i mi T sub sz x mx y my
    obtain ⟨u,mu,v,mv,z⟩ := h.thin i mi T sub sz x mx y my
    refine ⟨u,mu,v,mv,?_⟩
    rw [Clusters.side_face,Clusters.len_face]
    exact z
  intro i j x y f g
  have eq : Bundle.gap ((Bundle.orient S N).L x).u ((Bundle.orient S N).L y).u =
      Bundle.gap (S.L x).u (S.L y).u := Flight.gap_face (S.L y) (S.L x) N
  rw [eq,width,Clusters.side_face,Clusters.side_face,Clusters.len_face]
  exact h.again ⟨f.mem,f.left,f.right,f.ne⟩ ⟨g.mem,g.left,g.right,g.ne⟩

theorem Bounds.shift (h : Bounds S m b₀') (O : R3) :
    Bounds (S.inUnits O one_pos) m b₀' := by
  constructor
  · intro i x y l
    rw [Chords.moved_d,width,Clusters.moved_side,Clusters.moved_side]
    exact h.wide ⟨l.mem,l.left,l.right,l.ne⟩
  · intro i mi T sub sz x mx y my
    obtain ⟨u,mu,v,mv,z⟩ := h.thin i mi T sub sz x mx y my
    refine ⟨u,mu,v,mv,?_⟩
    rw [Clusters.moved_side,Clusters.moved_len]
    exact z
  intro i j x y f g
  rw [width,Clusters.moved_side,Clusters.moved_side,Clusters.moved_len]
  exact h.again ⟨f.mem,f.left,f.right,f.ne⟩ ⟨g.mem,g.left,g.right,g.ne⟩

theorem Bounds.of_pairs
    (w : ∀ ⦃i x y⦄, S.Hit i x y → S.d i ≤ ceiling (b₀' i+m)*width S i x y)
    (l : ∀ ⦃i x y⦄, S.Hit i x y → ceiling (b₀' i)*width S i x y ≤ 2*length S i x y) :
    Bounds S m b₀' := by
  refine ⟨w,?_,fun _ _ _ _ _ g => Or.inl (l g)⟩
  intro i mi T sub sz x mx y my
  refine ⟨x,mx,y,my,?_⟩
  by_cases e : x = y
  · subst y
    have z : side S i x x = 0 := by simp [side,Sample.Q,Site.residual,Site.foot]
    rw [z,norm_zero,mul_zero]
    exact mul_nonneg zero_le_two (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (pos _).le).trans (l ⟨mi,sub mx,sub my,e⟩)

theorem top_shift (S : Sample R3 χ) (m : ℕ) (b : Finset S.label → ℕ) (O : R3) (i) :
    top (S.inUnits O one_pos) m b i = top S m b i := by
  rw [top,Chords.moved_d]
  rfl

theorem width_le (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    width S i x y ≤ length S i x y := by
  refine max_le (side_le _ _ _ _) ?_
  rw [length_comm]
  exact side_le _ _ _ _

end
end Voronoi.Powers
