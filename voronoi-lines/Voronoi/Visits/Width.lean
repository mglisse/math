import Voronoi.Subsets.Local
import Voronoi.FixedWidth.Caps

/-!
# Transverse widths of projected sets of winners
-/

namespace Voronoi.Visits

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α : Type} {S : Sample R3 χ} {i j T U : Finset S.label} {x y : S.label}
variable {e : S.label × S.label} {k n b D m : ℕ} {u v : ℕ → ℕ}
variable {X Y Z : R3} {d h r c σ K A B H : ℝ} {a : ℤ}

def width (S : Sample R3 χ) (i T : Finset S.label) :=
  ⨆ p : ↥T × ↥T, ‖(S.L p.1.val).residual (S.Q i p.2.val)‖

theorem upper (i : Finset S.label) (hx : x ∈ T) (hy : y ∈ T) :
    ‖(S.L x).residual (S.Q i y)‖ ≤ width S i T := by
  let f := fun p : ↥T × ↥T => ‖(S.L p.1.val).residual (S.Q i p.2.val)‖
  exact le_ciSup (Set.finite_range f).bddAbove (⟨x,hx⟩,⟨y,hy⟩)

theorem measured (i : Finset S.label) (s : T.Nonempty) :
    Paths.Width S.L T (S.X i) (width S i T) := by
  letI := nonempty_coe_sort.mpr s
  let f := fun p : ↥T × ↥T => ‖(S.L p.1.val).residual (S.Q i p.2.val)‖
  obtain ⟨⟨x,y⟩,m⟩ := Finite.exists_max f
  exact ⟨⟨x.val,x.property,y.val,y.property,ciSup_le m⟩,fun _ l _ p => upper i l p⟩

theorem positive (mi : i ∈ S.M) (sub : T ⊆ i) (s : 2 ≤ T.card) : 0 < width S i T := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp s
  refine lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr ?_)) (upper i hx hy)
  intro h
  have b : S.Hit i x y := ⟨mi,sub hx,sub hy,ne⟩
  apply ContactOrder.different b.symm
  have a : (S.L x).atStation ((S.L x).station (S.Q i y)) = S.Q i y := h.symm
  exact a.symm.trans ((S.L x).eq_closest (S.X i) _ (by
    rw [a]
    exact congrArg (fun z : ℝ => z^2) ((S.s.mark _ mi).wins.radius b.right b.left)))

/-- The parameter of a subfamily is the dyadic index of the width. -/
def test : Subsets.Test ℤ := fun a L T X =>
  ∃ h, Paths.Width L T X h ∧ h ∈ Set.Icc ((2:ℝ)^a) (2*(2:ℝ)^a)

theorem stable : Subsets.Stable test := by
  rintro α q _ A T c X yes ⟨h,⟨⟨x,l,y,r,b⟩,u⟩,m⟩
  refine ⟨h,⟨⟨⟨x,yes x l⟩,mem_subtype.mpr l,⟨y,yes y r⟩,mem_subtype.mpr r,b⟩,
    fun _ p _ s => u _ (mem_subtype.mp p) _ (mem_subtype.mp s)⟩,m⟩

theorem valid : Guard.Bound (χ:=χ) (Subsets.Valid test) := by
  obtain ⟨u,s,r⟩ := FixedWidth.bound
  refine ⟨u,s,?_⟩
  rintro S ⟨a,p⟩
  change ∀ i ∈ S.M, ∃ h, Paths.Width S.L i (S.X i) h ∧
    h ∈ Set.Icc ((2:ℝ)^a) (2*(2:ℝ)^a) at p
  choose! h w b using p
  exact r S ⟨S.d,h,fun i m => ⟨rfl,w i m⟩,_,show 0 < (2:ℝ)^a by positivity,
    fun i m => b i m⟩

def band (S : Sample R3 χ) (i T : Finset S.label) := Dyadic.idx (width S i T)

theorem assigned (S : Sample R3 χ) : Subsets.Assigned S test (band S) := by
  intro i mi T sub s
  exact ⟨_,measured i (card_pos.mp (by omega)),Dyadic.band (positive mi sub (by omega : 2 ≤ T.card)) rfl⟩

end
end Voronoi.Visits
