import Voronoi.Falling.Colors

/-!
# The information carried by a borrower
-/

namespace Voronoi.Falling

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

structure Borrow (S : Sample R3 χ) (c ε η J : ℝ) (h w p : Finset S.label → ℝ) : Prop
    extends Scales.Criteria S c ε η J p w where
  short : ∀ i ∈ S.M, S.d i ≤ η/100000*w i
  posH : ∀ i ∈ S.M, 0 < h i
  width : ∀ i ∈ S.M, ∀ u ∈ i, ∀ x ∈ i, ‖(S.L u).residual (S.Q i x)‖ ≤ 2*h i
  wide : ∀ i ∈ S.M, ∃ u ∈ i, ∃ x ∈ i, h i ≤ ‖(S.L u).residual (S.Q i x)‖
  le : ∀ i ∈ S.M, h i ≤ S.d i
  cost : ∀ i ∈ S.M, 2*(w i)^2 ≤ h i*p i
  order : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j → h j ≤ h i
  gap : ∀ i ∈ S.M, ∀ j ∈ S.M, h j < h i → 2000000*h j ≤ h i
  scale : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*w i ≤ w j → Scales.Jump η (p i) (p j)
  separate : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*w i ≤ w j →
    Guard.band S i = Guard.band S j → ∀ x ∈ i, x ∈ j →
      J*w i ≤ ‖S.Q i x-S.Q j x‖ ∨ J*p i ≤ S.r i*‖normal S i x-normal S j x‖
  force : ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, ∀ y ∈ j,
    ‖S.Q j y-S.Q i x‖ ≤ w i → J*S.r i ≤ S.r j →
    p i ≤ S.r i*‖normal S i x-normal S j y‖

/-- A vote refers to a particular starting contact u. The conclusion
uses the pinned contacts x,y even when the comparison used u,v. -/
def Vote (S : Sample R3 χ) (H D T : ℝ) (i : Finset S.label) (u : S.label) (V : R3) :=
  ∀ j ∈ S.M, ∀ v ∈ j, ∀ x ∈ i, ∀ y ∈ j, ∀ z ∈ i,
    1000000*‖S.Q j v-S.Q i u‖ ≤ D →
    1000000*‖Height.h (S.L z).u (S.Q j v-S.Q i u)‖ ≤ H →
    1000*‖S.Q j v-S.Q j y‖ ≤ T →
    Ready S T i x j y → Scales.Fall T (S.r i) (normal S i x) (normal S j y) V

structure Plan (S : Sample R3 χ) (c ε η J : ℝ) (h w p : Finset S.label → ℝ)
    (tag : Keys S n) (axis : Fin n → R3) : Prop extends Borrow S c ε η J h w p where
  unit : ∀ k, ‖axis k‖ = 1
  signs : ∀ k l, axis k = axis l ∨ axis k = -axis l
  close : Close S ε h tag
  vote : ∀ i ∈ S.M, ∀ u ∈ i, Vote S (h i) (w i) (p i) i u (axis (tag i u))

namespace Borrow
variable (b : Borrow S c ε η J h w p)
include b

theorem pos (m : i ∈ S.M) : 0 < w i := b.toCriteria.pos m

theorem small (m : i ∈ S.M) : 1000000000*S.d i ≤ w i := by
  have t := b.setup
  have e : 1000000*η ≤ 1 := by linarith only [t.small,t.mesh,t.cube,t.sq,t.cap,t.pe]
  linarith only [b.short _ m,mul_le_mul_of_nonneg_right e (b.pos m).le,b.pos m]

theorem make (col : Coloring (χ:=χ) ε n) :
    ∃ (l : Keys S (Fintype.card (Fin n × Bool))), ∃ a, Plan S c ε η J h w p l a := by
  obtain ⟨f,r⟩ := base b.aligned b.cap b.setup.tiny
  obtain ⟨t,d⟩ := col S h b.posH b.width
  have tiny (i) (mi : i ∈ S.M) (x) (hx : x ∈ i) (u) (hu : u ∈ i) :
      ‖(S.L x).u-(S.L u).u‖ ≤ 1/1000 := by
    linarith only [b.aligned _ mi _ hx _ mi _ hu,b.setup.tiny]
  choose! Z valid using fun i mi x hx => FixedWidth.probe (tiny i mi x hx) (b.wide _ mi)
  obtain ⟨l,a,o,u,s,e⟩ := signed_colors d f.e f.norme
    (fun i x => FixedWidth.look S i x (Z i x))
  refine ⟨l,a,b,u,s,o,?_⟩
  intro i mi v hv j mj y hy x hx z hz v' hv' near high last ok
  rw [e]
  refine change r mi mj hv hy (b.posH _ mi) (b.le _ mi) (b.width _ mi)
    (valid _ mi _ hv) ?_ ?_ near ⟨_,hv',high⟩ (b.pt _ mi) (b.cost _ mi) ?_ last ok
  · linarith only [b.cap _ mi _ hv _ mj _ hy,b.setup.tiny]
  · linarith only [b.small mi,S.positive_d _ mi]
  linarith only [b.strong _ mi,b.lower _ mi,b.pos mi,Aspect.span mi hx hv]

end Borrow

end
end Voronoi.Falling
