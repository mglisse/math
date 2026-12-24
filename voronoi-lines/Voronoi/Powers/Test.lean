import Voronoi.Powers.Spread
import Voronoi.Visits.Width
import Voronoi.Precision.Square

/-!
# Using the measured diameter and width of a subset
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

/-- Color each subset using its own ratio of diameter to width. -/
def test : Subsets.Test ℕ := fun n L U X =>
  ∃ h : ℝ, Width L U X h ∧ 0 < h ∧
    (∃ x ∈ U, ∃ y ∈ U, lower n*h ≤ dist ((L x).foot X) ((L y).foot X)) ∧
    ∀ x ∈ U, ∀ y ∈ U, dist ((L x).foot X) ((L y).foot X) ≤ ceiling n*h

theorem keep : Subsets.Stable test := by
  rintro α q _ A T c X yes ⟨h,⟨⟨x,l,y,r,b⟩,u⟩,p,⟨z,e,w,v,k⟩,t⟩
  refine ⟨h,⟨⟨⟨x,yes x l⟩,mem_subtype.mpr l,⟨y,yes y r⟩,mem_subtype.mpr r,b⟩,
    fun _ m _ s => u _ (mem_subtype.mp m) _ (mem_subtype.mp s)⟩,p,
    ⟨⟨z,yes z e⟩,mem_subtype.mpr e,⟨w,yes w v⟩,mem_subtype.mpr v,k⟩,
    fun _ m _ s => t _ (mem_subtype.mp m) _ (mem_subtype.mp s)⟩

theorem compare (n : ℕ) : 0 ≤ lower n ∧ ceiling n ≤ 2*(lower n)^2 := by
  cases n with
  | zero => norm_num [lower,ceiling]
  | succ n =>
    rw [twice,lower]
    exact ⟨(pos _).le,by linarith only [sq_nonneg (ceiling n)]⟩

theorem valid_at (j₀ : ℕ) : Guard.Bound (χ:=χ) (Subsets.Valid test) (Agreement.Bound j₀) := by
  obtain ⟨u,s,r⟩ := Precision.bound_at (χ:=χ) j₀
  refine ⟨u,s,?_⟩
  rintro S ⟨n,f⟩
  change ∀ i ∈ S.M, ∃ h : ℝ, Width S.L i (S.X i) h ∧ 0 < h ∧
    (∃ x ∈ i, ∃ y ∈ i, lower n*h ≤ dist (S.Q i x) (S.Q i y)) ∧
     ∀ x ∈ i, ∀ y ∈ i, dist (S.Q i x) (S.Q i y) ≤ ceiling n*h at f
  choose! h w p l b using f
  refine r S ⟨S.d,h,fun _ m => ⟨rfl,w _ m⟩,lower n,(compare n).1,?_⟩
  intro i mi
  obtain ⟨x,hx,y,hy,d⟩ := l _ mi
  obtain ⟨z,v,g,e⟩ := Bundle.achieved mi
  have above := e.ge.trans (b _ mi _ g.left _ g.right)
  have below := d.trans ((S.s.mark _ mi).spread x hx y hy)
  have big := above.trans (mul_le_mul_of_nonneg_right (compare n).2 (p _ mi).le)
  exact ⟨(le_div_iff₀ (p _ mi)).mpr (by
    linarith only [mul_le_mul_of_nonneg_right below (S.positive_d _ mi).le]),
    (div_le_iff₀ (p _ mi)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right big (S.positive_d _ mi).le])⟩

theorem valid : Guard.Bound (χ:=χ) (Subsets.Valid test) := 
  (valid_at 1).classical_rate

end
end Voronoi.Powers
