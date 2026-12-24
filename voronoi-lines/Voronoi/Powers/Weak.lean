import Voronoi.Powers.Links

/-!
# A triple has at most one pair with little width and little tilt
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

/-- Such a pair changes the distance from any of the contacts by
less than half the total width. -/
def Weak (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  2*(Bundle.gap (S.L x).u (S.L y).u*S.d i + width S i x y) < Visits.width S i i

theorem weak_swap (h : Weak S i x y) : Weak S i y x := by
  rwa [Weak,flip,symmetry]

theorem Weak.near (h : Weak S i x y) (f : S.Hit i x y) (m : z ∈ i) :
    ‖side S i y z‖ < ‖side S i x z‖ + Visits.width S i i/2 := by
  unfold Weak at h
  linarith only [h,residual f m]

theorem weak_same (sz : i.card = 3) (f : S.Hit i x y) (g : S.Hit i x u)
    (b : Weak S i x y) (c : Weak S i x u) : u = y := by
  by_contra ne
  have eq : i = {x,y,u} := by
    symm
    apply eq_of_subset_of_card_le
    · intro w mw
      simp only [mem_insert,mem_singleton] at mw
      rcases mw with rfl|rfl|rfl
      · exact f.left
      · exact f.right
      exact g.right
    simp [f.ne,g.ne,Ne.symm ne,sz]
  let H := Visits.width S i i
  have p : 0 < H := Visits.positive f.mem (Subset.refl _) (by omega)
  obtain ⟨v,mv,z,mz,l⟩ := (Visits.measured (S:=S) i (T:=i) ⟨x,f.left⟩).1
  change H ≤ ‖side S i v z‖ at l
  have a : ‖side S i x z‖ < H/2 := by
    have e : ‖side S i z z‖ = 0 := by simp [side,Sample.Q,Site.residual,Site.foot]
    have w := mz
    rw [eq] at w
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl
    · linarith only [p,e]
    · have h : ‖side S i x z‖ < ‖side S i z z‖ + H/2 := (weak_swap b).near f.symm mz
      linarith only [e,h]
    have h : ‖side S i x z‖ < ‖side S i z z‖ + H/2 := (weak_swap c).near g.symm mz
    linarith only [e,h]
  rw [eq] at mv
  simp only [mem_insert,mem_singleton] at mv
  rcases mv with rfl|rfl|rfl
  · linarith only [p,l,a]
  · have w : ‖side S i v z‖ < ‖side S i x z‖ + H/2 := b.near f mz
    linarith only [l,a,w]
  have w : ‖side S i v z‖ < ‖side S i x z‖ + H/2 := c.near g mz
  linarith only [l,a,w]

theorem weak_unique (sz : i.card = 3) (f : S.Hit i x y) (g : S.Hit i u v)
    (b : Weak S i x y) (c : Weak S i u v) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) :=
  one_pair (P:=Weak S i) weak_swap (weak_same sz) sz f g b c

theorem weak_long (f : S.Hit i x y) (d : S.d i ≤ 2*length S i x y)
    (w : 18*width S i x y < Visits.width S i i) : Weak S i x y := by
  unfold Weak
  linarith only [w,gap_length f,
    mul_le_mul_of_nonneg_left d (Bundle.gap_nonneg (S.L x).u (S.L y).u)]

end
end Voronoi.Powers
