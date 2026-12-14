import Voronoi.Exponent.HeightControl

/-!
# The cost of a label at a horizontal node

The full-sample data give the positive side of (31). The other side
comes from one inner witness. The resulting bounds on feet at a
nearby position need no winning condition there.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {l : Site E} {κ : ℝ} {A : Annuli n κ}

noncomputable def size (N : E) (l : Site E) := ‖l.p‖ + |z N l.u|

structure Node (S : Sample E χ) (N : E) where
  O : E
  flat : z N O = 0
  core : ℝ
  pos : 0 < core

namespace Node

variable (u : Node S N)

noncomputable def cost (x : S.label) := max (size N (S.L x)) (max ‖u.O‖ u.core)
noncomputable def radius (i : Finset S.label) := ‖S.W N i-u.O‖

theorem ord (x) : size N (S.L x) ≤ u.cost x := le_max_left _ _
theorem center (x) : ‖u.O‖ ≤ u.cost x := (le_max_left _ _).trans (le_max_right _ _)
theorem small (x) : u.core ≤ u.cost x := (le_max_right _ _).trans (le_max_right _ _)
theorem cost_pos (x) : 0 < u.cost x := u.pos.trans_le (u.small x)

def Seen (x : S.label) := ∃ i ∈ S.M, x ∈ i ∧ u.radius i ≤ u.core

structure Packed (A : Annuli n κ) (x y : S.label) : Prop where
  core : u.core = A.core
  first : ∃ i, S.Hit i x y ∧ u.radius i ≤ u.core
  more : ∀ k, ∃ i, S.Hit i x y ∧ u.radius i ∈ Icc (A.lo k) (A.hi k)

variable {u}

theorem Packed.symm (p : u.Packed A x y) : u.Packed A y x := by
  obtain ⟨i,h,r⟩ := p.first
  refine ⟨p.core,⟨i,h.symm,r⟩,?_⟩
  intro k
  obtain ⟨j,g,b⟩ := p.more k
  exact ⟨j,g.symm,b⟩

theorem Packed.left (p : u.Packed A x y) : u.Seen x := by
  obtain ⟨i,h,r⟩ := p.first
  exact ⟨i,h.mem,h.left,r⟩

theorem Packed.right (p : u.Packed A x y) : u.Seen y := p.symm.left

theorem Packed.diff (p : u.Packed A x y) : S.color x ≠ S.color y := by
  obtain ⟨i,h,_⟩ := p.first
  exact h.ne_color

theorem Packed.select (p : u.Packed A x y) (f : Fin b ↪o Fin n) : u.Packed (A.select f) x y :=
  ⟨p.core,p.first,fun k => p.more (f k)⟩

theorem horizontal (u : Node S N) (i) : ‖S.W N i‖ ≤ u.radius i + ‖u.O‖ :=
  norm_le_norm_sub_add _ _

theorem base (u : Node S N) (i) : ‖u.O‖ ≤ u.radius i + ‖S.W N i‖ := by
  rw [radius,norm_sub_rev]; exact norm_le_norm_sub_add _ _

theorem diff (u : Node S N) (i j) : ‖S.W N i-S.W N j‖ ≤ u.radius i + u.radius j := by
  rw [← sub_sub_sub_cancel_right _ _ u.O]; exact norm_sub_le _ _

end Node

theorem foot_cap (unit : ‖N‖ = 1) (sz : size N l ≤ d)
    (w : ‖h N X‖ ≤ 2*d) (b : |z N X| ≤ 3) : ‖l.foot X‖ ≤ 6*d ∧ |l.station X| ≤ 5*d := by
  have r : ‖l.p‖ ≤ d := (le_add_of_nonneg_right (abs_nonneg _)).trans sz
  have m : |z N l.u| ≤ d := (le_add_of_nonneg_left (norm_nonneg _)).trans sz
  have a : |l.station X| ≤ 5*d := by
    rw [Site.station,dot unit,real_inner_comm (h N X)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have q := horizontal_dot unit X l.u
    rw [l.unit,mul_one] at q
    linarith only [q,w,mul_le_mul m b (abs_nonneg _) ((abs_nonneg _).trans m)]
  refine ⟨?_,a⟩
  rw [Site.foot,Site.atStation]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,l.unit,mul_one]
  linarith only [a,r]

structure Controlled (N : E) (l : Site E) (d : ℝ) : Prop where
  small : size N l ≤ d
  alt : |z N l.p| ≤ 30*d^2

namespace Controlled

theorem base (v : Controlled N l d) : ‖l.p‖ ≤ d :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans v.small

theorem tilt (v : Controlled N l d) : |z N l.u| ≤ d :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans v.small

theorem grow (v : Controlled N l d) (le : d ≤ r) : Controlled N l r :=
  ⟨v.small.trans le,v.alt.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((norm_nonneg _).trans v.base) le 2) (by norm_num))⟩

theorem at_point (v : Controlled N l d) (unit : ‖N‖ = 1)
    (w : ‖h N X‖ ≤ 2*d) (b : |z N X| ≤ 3) :
    ‖l.foot X‖ ≤ 6*d ∧ |z N (l.foot X)| ≤ 35*d^2 := by
  obtain ⟨q,t⟩ := foot_cap unit v.small w b
  refine ⟨q,?_⟩
  rw [Site.foot,Site.atStation,map_add,map_smul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [v.alt,mul_le_mul t v.tilt (abs_nonneg _) ((abs_nonneg _).trans t)]

end Controlled
end Voronoi.Exponent.NearFoot
