import Voronoi.Falling.Orders

/-!
# The diameter rows and width columns for all the marks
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

/-- The parameter h records the lower endpoint of the width band. -/
structure Rows (S : Sample R3 χ) (c ε η J : ℝ) (a t h : Finset S.label → ℝ) : Prop
    extends Group S c J a t where
  setup : Setup c ε η J
  choice : 128000000*c ≤ 1
  pos : ∀ i ∈ S.M, 0 < h i
  width : ∀ i ∈ S.M, h i ≤ a i*S.d i ∧ a i*S.d i ≤ 2*h i
  order : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j → h j ≤ h i
  gap : ∀ i ∈ S.M, ∀ j ∈ S.M, h j < h i → 10000000*(a j*S.d j) ≤ ε*h i

namespace Rows
variable (b : Rows S c ε η J a t h)
include b

theorem sub (d : I ⊆ S.M) : Rows (S.within I d) c ε η J a t h :=
  ⟨b.toGroup.sub d,b.setup,b.choice,fun _ m => b.pos _ (d m),fun _ m => b.width _ (d m),
    fun _ m _ l => b.order _ (d m) _ (d l),fun _ m _ l => b.gap _ (d m) _ (d l)⟩

theorem shift (O : R3) : Rows (S.inUnits O one_pos) c ε η J a t h := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Rows T c ε η J a t h
  refine ⟨⟨⟨b.pa,b.pt,?_,?_⟩,b.small,b.dir,b.near,?_,?_⟩,b.setup,b.choice,b.pos,?_,?_,?_⟩
  · intro i mi
    exact (s _).trans (b.size _ mi)
  · intro i mi
    obtain ⟨⟨u,hu,x,hx,v⟩,f⟩ := b.band _ mi
    rw [s]
    refine ⟨⟨u,hu,x,hx,?_⟩,?_⟩
    · change 1*a i*S.d i ≤ ‖(T.L u).residual (T.Q i x)‖
      rw [shifted]
      exact v
    intro u hu x hx
    change ‖(T.L u).residual (T.Q i x)‖ ≤ a i*S.d i
    rw [shifted]
    exact f _ hu _ hx
  · intro i mi x hx j mj y hy
    rw [Guard.normal_shift,Guard.normal_shift]
    exact b.cap _ mi _ hx _ mj _ hy
  · intro i mi j mj
    rw [r,r,g,g]
    exact b.bands _ mi _ mj
  · intro i mi
    rw [s]
    exact b.width _ mi
  · intro i mi j mj
    rw [s,s]
    exact b.order _ mi _ mj
  intro i mi j mj
  rw [s]
  exact b.gap _ mi _ mj

theorem strong (m : i ∈ S.M) : 32000*S.d i ≤ t i/2 := by
  rw [b.size _ m]
  have e : 64000*a i ≤ 1 := by linarith only [b.small _ m,b.setup.tiny]
  linarith only [mul_le_mul_of_nonneg_left e (b.pt _ m).le]

theorem width_le (m : i ∈ S.M) : h i ≤ S.d i := by
  have e : a i ≤ 1 := by linarith only [b.small _ m,b.setup.cap]
  exact (b.width _ m).1.trans (mul_le_of_le_one_left (S.positive_d _ m).le e)

theorem identity (m : i ∈ S.M) : S.d i ^ 2 = t i*(a i*S.d i) := by
  rw [← mul_assoc,← b.size _ m,pow_two]

theorem high (m : i ∈ S.M) (hu : u ∈ i) (hx : x ∈ i) :
    ‖(S.L u).residual (S.Q i x)‖ ≤ 2*h i :=
  ((b.band _ m).2 _ hu _ hx).trans (b.width _ m).2

theorem low (m : i ∈ S.M) :
    ∃ u ∈ i, ∃ x ∈ i, h i ≤ ‖(S.L u).residual (S.Q i x)‖ := by
  obtain ⟨u,hu,x,hx,v⟩ := (b.band _ m).1
  rw [one_mul] at v
  exact ⟨u,hu,x,hx,(b.width _ m).1.trans v⟩

theorem answer (m : i ∈ S.M) (hx : x ∈ i) :
    ∃ U, ‖U‖ = 1 ∧ ∀ V, ‖U-V‖ ≤ c →
      Answer S c ε J (a i) (t i/2) (S.d i) i x V := by
  have f := PathData.start (a:=a) m hx
  refine f.answer b.setup b.cap (by linarith only [b.setup.ph]) (b.pa _ m) (b.pt _ m)
    (b.size _ m) (b.toGroup.obstacle b.choice m hx) f.start ?_
  intro u hu
  exact ⟨_,f.start,b.near _ m _ hu _ hx⟩

end Rows

end
end Voronoi.Falling
