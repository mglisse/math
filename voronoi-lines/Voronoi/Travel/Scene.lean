import Voronoi.Travel.Local

/-!
# Ordering the normals at a common length
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ : ℕ}

structure Range (p : Polar.Test R3 q χ) (S : Sample R3 χ) (T D : ℝ) (U : R3) : Prop where
  strides : Strides S T
  cap : Cap S U
  pos : 0 < D
  cost : 1000000*Width.cut p*D ≤ T
  short : ∀ i ∈ S.M, S.d i ≤ D
  bands : BandGap 4 S
  common : Common S (p.δ/8)

structure Patch (p : Polar.Test R3 q χ) (S : Sample R3 χ) (T D : ℝ) (U : R3) : Prop
    extends Range p S T D U where
  box : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*D

def scale (S : Sample R3 χ) (D : ℝ) (i : Finset S.label) := D / S.r i

def key (S : Sample R3 χ) (D : ℝ) (z : Finset S.label → R3)
    (g : Finset S.label → Finset S.label) :=
  Width.radial z (scale S D) ∘ g

def small (S : Sample R3 χ) (D : ℝ) (i : Finset S.label) := scale S D i / 100

structure Marks (S : Sample R3 χ) (z : Finset S.label → R3) : Prop where
  head : ∀ i ∈ S.M, ∃ x ∈ i, z i = normal S i x

theorem heads (S : Sample R3 χ) : ∃ z, Marks S z := by
  obtain ⟨x,h⟩ := S.choose_role 0
  exact ⟨fun i => normal S i (x i),⟨fun i m => ⟨_,(h _ m).1,rfl⟩⟩⟩

theorem Marks.unit (z : Marks S z₀) (i) (m : i ∈ S.M) : ‖z₀ i‖ = 1 := by
  obtain ⟨x,h,e⟩ := z.head _ m
  rw [e,norm_normal m h]

theorem scale_pos (pd : 0 < D) (i) (m : i ∈ S.M) : 0 < scale S D i :=
  div_pos pd (S.positive_r _ m)

theorem space (z : Marks S z₀) (pd : 0 < D) :
    Grouping.Spacing S.M (Width.radial z₀ (scale S D)) (small S D) (scale S D) := by
  have a := Width.radial_spacing z.unit (scale_pos pd)
  refine ⟨a.pos,fun i h => ?_,a.lip,?_⟩
  · unfold small
    linarith only [a.pos _ h]
  intro i m j b close v
  unfold small at v ⊢
  linarith only [close,v,a.pos _ m]

structure Scene (p : Polar.Test R3 q χ) (S : Sample R3 χ) (T D : ℝ) (U : R3)
    (z : Finset S.label → R3) (g : Finset S.label → Finset S.label) : Prop
    extends Patch p S T D U, Marks S z where
  grid : Grouping.Class S.M (Width.radial z (scale S D)) (small S D) g

namespace Scene
variable (h : Scene p S T D U z₀ g)
include h

theorem edge (mi : i ∈ S.M) (mx : x ∈ i) : dist (normal S i x) (z₀ i) ≤ scale S D i := by
  obtain ⟨y,l,e⟩ := h.head _ mi
  rw [e,dist_eq_norm,scale,le_div_iff₀' (S.positive_r _ mi),same_station mi]
  exact (Aspect.span mi mx l).trans (h.short _ mi)

theorem near (mi : i ∈ S.M) (mx : x ∈ i) :
    dist (normal S i x) (key S D z₀ g i) ≤ 3*scale S D i := by
  have a := Width.dev (h.unit _ mi) (scale_pos h.pos _ mi)
  have b := h.grid.close _ mi
  unfold small at b
  let V := Width.radial z₀ (scale S D)
  refine (dist_triangle (normal S i x) (z₀ i) (V (g i))).trans ?_
  linarith only [h.edge mi mx,a,b,dist_triangle (z₀ i) (V i) (V (g i)),scale_pos h.pos _ mi]

theorem ratio (mi : i ∈ S.M) (mj : j ∈ S.M)
    (l : 0 < dist (key S D z₀ g i) (key S D z₀ g j)) :
    scale S D i ≤ 400*dist (key S D z₀ g i) (key S D z₀ g j) := by
  have ne : g i ≠ g j := fun e => l.ne' (by simp [key,e])
  have b := (h.grid.apart _ mi _ mj rfl ne).1
  unfold small at b
  unfold key
  simpa only [Function.comp_apply] using (show scale S D i ≤
      400*dist (Width.radial z₀ (scale S D) (g i)) (Width.radial z₀ (scale S D) (g j))
    by linarith only [b])

theorem terminal (mi : i ∈ S.M) (mj : j ∈ S.M) (e : key S D z₀ g i = key S D z₀ g j) :
    S.r j < 4*S.r i := by
  have b := h.grid.close _ mi
  have l := (Width.radial_spacing h.unit (scale_pos h.pos)).lip i mi (g i) (h.grid.mem _ mi)
  have r : scale S D (g i) = scale S D (g j) := by
    have d := congrArg norm e
    simp only [key,Function.comp_apply,Width.stretch (h.unit _ (h.grid.mem _ mi))
      (scale_pos h.pos _ (h.grid.mem _ mi)),Width.stretch (h.unit _ (h.grid.mem _ mj))
      (scale_pos h.pos _ (h.grid.mem _ mj)),add_right_inj] at d
    exact d
  have z := h.grid.minimal _ mj
  unfold small at b z
  have a : scale S D i < 4*scale S D j := by linarith only [l,b,r,z,scale_pos h.pos _ mi]
  unfold scale at a
  rw [← mul_div_assoc,div_lt_div_iff₀ (S.positive_r _ mi) (S.positive_r _ mj)] at a
  exact lt_of_mul_lt_mul_left (by linarith only [a] : D*S.r j < D*(4*S.r i)) h.pos.le

theorem band (mi : i ∈ S.M) (mj : j ∈ S.M) (e : key S D z₀ g i = key S D z₀ g j) :
    Guard.band S i = Guard.band S j := by
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with l|l|l
  · exact False.elim ((h.terminal mi mj e).not_ge (h.bands _ mi _ mj l))
  · exact l
  exact False.elim ((h.terminal mj mi e.symm).not_ge (h.bands _ mj _ mi l))

end Scene

end
end Voronoi.Travel

