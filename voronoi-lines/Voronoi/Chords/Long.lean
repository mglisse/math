import Voronoi.Chords.Score

/-!
# Two further winners with long relative offsets
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

namespace Mixed
variable (p : Mixed S c i x y)
include p

theorem arm_bound (h : z ∈ i) : arm S x z ≤ 202*S.d i := by
  linarith only [arm_fits S x z,((S.L z).sizes _).1.trans (p.size _ h),
    p.left,mul_le_mul_of_nonneg_right p.cap p.pd.le,p.pd]

theorem ray_at_scaled (h : z ∈ i) (e : 0 < arm S x z) (m : 0 < M)
    (hx : ‖S.Q i x‖ ≤ d) (hz : ‖S.Q i z‖ ≤ d) (small : 2*M*d^2 ≤ 100000*(S.d i)^2) :
    |inner ℝ (ray S x z) (view S i)| ≤ 100000 * mass S i / (M*arm S x z) := by
  rw [le_div_iff₀ (mul_pos m e),mul_comm,mul_assoc,← abs_of_pos e,
    ← abs_mul,ray_dot _ e]
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_left_comm _ (100000:ℝ),p.moment]
  linarith only [mul_le_mul_of_nonneg_left (win_cost p h hx hz) m.le,small]

theorem ray_at (h : z ∈ i) (d : 0 < arm S x z) :
    |inner ℝ (ray S x z) (view S i)| ≤ 100000 * mass S i / arm S x z := by
  rw [le_div_iff₀ d,mul_comm,← abs_of_pos d,← abs_mul,ray_dot _ d]
  exact win_dot p h

theorem ray_other_scaled (d : 0 < arm S x z) (b : 1 ≤ M)
    (small : 10*M*‖S.Q i x‖^2 ≤ 4*S.d i^2) :
    inner ℝ (ray S x z) (view S i) ≤ mass S i / (M*arm S x z) + M*arm S x z / ‖S.X i‖ := by
  have pm := zero_lt_one.trans_le b
  have pg := mul_pos pm d
  apply le_of_mul_le_mul_left _ pg
  rw [mul_assoc,ray_dot _ d,mul_add,mul_div_cancel₀ _ pg.ne',← mul_div_assoc,← sq]
  have s : 10*M*‖S.Q i x‖^2/‖S.X i‖ ≤ 4*mass S i := by
    rwa [div_le_iff₀ p.length,mul_comm _ ‖S.X i‖,mul_left_comm,p.moment]
  have u : M*(arm S x z)^2/‖S.X i‖ ≤ (M*arm S x z)^2/‖S.X i‖ := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ b (by decide)) (sq_nonneg _)) p.length.le
  have t := mul_le_mul_of_nonneg_left (apply_score p z) pm.le
  rw [mul_add,mul_add,← mul_div_assoc,← mul_div_assoc,mul_left_comm M (4:ℝ) (arm S x z ^2),
    mul_div_assoc (4:ℝ),← mul_assoc M (10:ℝ),mul_comm M (10:ℝ)] at t
  linarith only [t,s,u,mul_nonneg (mul_pos pm p.length).le (sq_nonneg (aim S i z))]

theorem ray_other (d : 0 < arm S x z) :
    inner ℝ (ray S x z) (view S i) ≤ mass S i / arm S x z + arm S x z / ‖S.X i‖ := by
  have w : ‖S.Q i x‖ ≤ (1/10)*S.d i := p.tiny.trans
    (mul_le_mul_of_nonneg_right (by linarith only [p.cap]) p.pd.le)
  simpa only [one_mul] using p.ray_other_scaled d le_rfl
    (by linarith only [pow_le_pow_left₀ (norm_nonneg _) w 2,sq_nonneg (S.d i)])

end Mixed

/-- A unit direction and a usable length. The usual choice is a
relative offset divided by its norm, with this norm as the length. -/
structure ArmTest (S : Sample R3 χ) (i : Finset S.label) (x : S.label) (U : R3) (H : ℝ) : Prop where
  pos : 0 < H
  top : H ≤ 202*S.d i
  unit : ‖U‖ = 1
  perp : 2*|inner ℝ (S.L x).u U| ≤ 1
  own : |inner ℝ U (view S i)| ≤ 100000 * mass S i / H

def AtView (S : Sample R3 χ) (j : Finset S.label) (U : R3) (H : ℝ) :=
  inner ℝ U (view S j) ≤ mass S j / H + H / ‖S.X j‖

/-- A direction measured at a moving projection may also incur a
small proportion of the turn itself. -/
def Across (S : Sample R3 χ) (i j : Finset S.label) (U : R3) (H : ℝ) :=
  inner ℝ U (view S j) ≤ 10*(aperture S i+aperture S j +
    (mass S i+mass S j)/H + H/‖S.X j‖) + change S i j/1000

theorem AtView.across (h : AtView S j U H) (p : Pose S i) (q : Pose S j)
    (pos : 0 < H) : Across S i j U H := by
  unfold Across change
  unfold AtView at h
  rw [add_div]
  linarith only [h,p.ap,q.ap,div_pos p.ma pos,div_pos q.ma pos,div_pos pos q.length,
    norm_nonneg (view S i-view S j)]

theorem Mixed.test (p : Mixed S c i x y) (l : u ∈ i) (d : 0 < arm S x u)
    (s : Chords.slope S x u ≤ 1/2) : ArmTest S i x (ray S x u) (arm S x u) :=
  ⟨d,p.arm_bound l,ray_unit _ d,by linarith only [ray_perp _ d,s],p.ray_at l d⟩

/-- Two tests at different steps on a fixed edge. The box condition
concerns their directions from the same reference point. -/
structure Aligned (S : Sample R3 χ) (c : ℝ) (i j : Finset S.label) (x y : S.label)
    (U V : R3) (H L : ℝ) : Prop where
  a : Mixed S c i x y
  b : Mixed S c j x y
  cap : change S i j ≤ 1
  l : ArmTest S i x U H
  r : ArmTest S j x V L
  first : Across S i j U H
  last : Across S j i V L
  near : ‖U-V‖ ≤ 1/100

variable {L : ℝ}

namespace Aligned
variable (p : Aligned S c i j x y U V H L)
include p

theorem bound :
    change S i j ≤ 10000000*(aperture S i+aperture S j +
      (mass S i+mass S j)/H + (mass S i+mass S j)/L +
      H/‖S.X j‖ + L/‖S.X i‖) := by
  have n := p.l.pos
  have m := p.r.pos
  have a := p.a.length
  have b := p.b.length
  have s := p.a.ma
  have t := p.b.ma
  have f := p.a.projection p.a.hit.left
  have g := p.b.projection p.b.hit.left
  have l := p.l.own
  have r := p.r.own
  have h := p.first
  have k := p.last
  unfold Across at h k
  rw [change_symm] at k
  have c : 0 ≤ change S i j := norm_nonneg _
  have x₀ := p.a.ap
  have y₀ := p.b.ap
  have w := screen_pos p.a.unit p.b.unit p.cap (S.L x).unit p.l.unit p.l.perp p.near
    h k (by positivity) (by positivity)
  unfold aim at f g
  rw [← change,add_div,add_div] at w
  rw [mul_div_assoc] at l r
  rw [add_div,add_div]
  linarith only [w,f,g,l,r,x₀,y₀,div_pos s n,div_pos s m,div_pos t n,div_pos t m,
    div_pos n b,div_pos m a]

end Aligned

/-- Only the estimate in diameter order is used to rule out a
sequence of repeated observations. -/
structure Long (S : Sample R3 χ) (c : ℝ) (i j : Finset S.label) (x y : S.label)
    (H L : ℝ) : Prop where
  a : Mixed S c i x y
  b : Mixed S c j x y
  posH : 0 < H
  topH : H ≤ 202*S.d i
  posL : 0 < L
  topL : L ≤ 202*S.d j
  bound : S.d i ≤ S.d j →
    change S i j ≤ 10000000*(aperture S i+aperture S j +
      (mass S i+mass S j)/H + (mass S i+mass S j)/L +
      H/‖S.X j‖ + L/‖S.X i‖)

theorem Aligned.long (p : Aligned S c i j x y U V H L) : Long S c i j x y H L :=
  ⟨p.a,p.b,p.l.pos,p.l.top,p.r.pos,p.r.top,fun _ => p.bound⟩

/-- A bound on the full turn using only the earlier test length. -/
def Direct (S : Sample R3 χ) (i j : Finset S.label) (H : ℝ) :=
  S.d i ≤ S.d j →
    change S i j ≤ 2*aperture S i+2*aperture S j+(mass S i+mass S j)/H

theorem Direct.long (h : Direct S i j H) (p : Mixed S c i x y) (q : Mixed S c j x y)
    (a : 0 < H) (b : H ≤ 202*S.d i) (d : 0 < L) (e : L ≤ 202*S.d j) :
    Long S c i j x y H L := by
  refine ⟨p,q,a,b,d,e,fun ord => ?_⟩
  have t := add_pos p.ma q.ma
  linarith only [h ord,p.ap,q.ap,div_pos t a,div_pos t d,div_pos a q.length,div_pos d p.length]

namespace Long
variable (p : Long S c i j x y H L)
include p

theorem forbid (ord : S.d i ≤ S.d j) (pt : 0 < θ) (lo : D ≤ θ*change S i j)
    (a : 1000000000*θ*aperture S i ≤ D) (b : 1000000000*θ*aperture S j ≤ D)
    (l : 1000000000*θ*(mass S i+mass S j) ≤ D*H)
    (r : 1000000000*θ*(mass S i+mass S j) ≤ D*L)
    (s : 1000000000000*θ*S.d i ≤ D*‖S.X j‖)
    (t : 1000000000000*θ*S.d j ≤ D*‖S.X i‖) : False := by
  have high {u v : ℝ} (q : 0 < v) (w : 1000000000*θ*u ≤ D*v) :
      1000000000*θ*(u/v) ≤ D := by rwa [← mul_div_assoc,div_le_iff₀ q]
  have e := high p.b.length (u:=H) (by
    linarith only [s,mul_le_mul_of_nonneg_left p.topH pt.le,mul_pos pt p.a.pd])
  have f := high p.a.length (u:=L) (by
    linarith only [t,mul_le_mul_of_nonneg_left p.topL pt.le,mul_pos pt p.b.pd])
  linarith only [lo,a,b,e,f,high p.posH l,high p.posL r,
    mul_le_mul_of_nonneg_left (p.bound ord) pt.le,mul_pos pt p.a.ap]

end Long

end
end Voronoi.Chords
