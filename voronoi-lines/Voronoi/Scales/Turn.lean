import Voronoi.Scales.Colors
import Voronoi.Synchrony.Angular

/-!
# Pressure at the assigned scale, measured from a winning line
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}

/-- The angular trigger uses the longer scale D/b, where b is the
transverse unit. In particular it no longer involves the direction grid. -/
def Trigger (J c B r R d : ℝ) :=
  J*r ≤ R ∨ (B ≤ c*r*d ∧ B ≤ c*R*d)

structure Fall (B r : ℝ) (X Y V : R3) : Prop where
  size : B ≤ 32000*r*‖X-Y‖
  sign : ‖X-Y‖ ≤ 16*(inner ℝ V X-inner ℝ V Y)

theorem Trigger.test (pb : 0 < b) (pos : 0 < B) (t : Trigger J c B r R d) :
    Aspect.Test J c (32*b) (B*b) r R d := by
  rcases t with h|⟨h,k⟩
  · exact .inl h
  right
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h pb.le,mul_pos pos pb]
  linarith only [mul_le_mul_of_nonneg_right k pb.le,mul_pos pos pb]

theorem fall (p : Setup c ε η J) (pb : 0 < b)
    (l : Aspect.Tilt (32*b) (B*b) r X Y U) (v : ‖U-V‖ ≤ c) :
    Fall B r X Y V := by
  constructor
  · apply le_of_mul_le_mul_right _ pb
    linarith only [l.size]
  have z := (real_inner_le_norm (U-V) (X-Y)).trans
    (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  rw [inner_sub_left] at z
  rw [← inner_sub_right]
  linarith only [z,l.sign,mul_le_mul_of_nonneg_right p.tiny (norm_nonneg (X-Y)),
    norm_nonneg (X-Y)]

theorem change_axis (pb : 0 < b) (pe : 0 < ε) (pd : 0 < D)
    (u : ‖U‖ = 1) (v : ‖V‖ = 1) (gap : ‖U-V‖ ≤ 65544*b)
    (h : ‖X-Y‖ ≤ 2*(ε/100000)*D)
    (a : ‖Height.h V (X-Y)‖ ≤ 100*b*(ε/100000)*D) :
    dist (Bundle.stretch U (32*b) X) (Bundle.stretch U (32*b) Y) ≤ 2*ε*D := by
  have t : 0 < 32*b := by positivity
  rw [Bundle.measured t,max_le_iff,dist_eq_norm,inv_mul_le_iff₀ t]
  refine ⟨by linarith only [h,mul_pos pe pd],?_⟩
  linarith only [Bundle.projection u v (X-Y),a,
    mul_le_mul gap h (norm_nonneg _) (by positivity),mul_pos pb (mul_pos pe pd)]

/-- The common line used to estimate the transverse displacement may be
any winner of the first observation. -/
def Response (S : Sample R3 χ) (c ε J B b : ℝ) (i : Finset S.label) (x : S.label) (V : R3) :=
  ∀ j ∈ S.M, ∀ y ∈ j, ∀ z ∈ i,
    ‖S.Q j y-S.Q i x‖ ≤ 2*(ε/100000)*(B*b) →
    ‖Height.h (S.L z).u (S.Q j y-S.Q i x)‖ ≤ 100*b*(ε/100000)*(B*b) →
    Trigger J c B (S.r i) (S.r j) ‖normal S i x-normal S j y‖ →
    Fall B (S.r i) (normal S i x) (normal S j y) V

theorem response (p : Setup c ε η J) (h : Group S c τ J a t) (law : Law K a)
    (l : 128000000*c ≤ τ) (mi : i ∈ S.M) (mx : x ∈ i) (tb : t i ≤ B)
    (f : Loan S η (a B) (diam a B) i k) :
    ∃ U, ‖U‖ = 1 ∧ ∀ V, ‖U-V‖ ≤ c → Response S c ε J B (a B) i x V := by
  have b : t k = B := by
    have e := (h.size _ f.mem).symm.trans f.size
    exact le_antisymm (law.order ((h.pos _ mi).trans_le tb) e.le)
      (law.order (h.pos _ f.mem) e.ge)
  have pb := law.pos ((h.pos _ mi).trans_le tb)
  obtain ⟨z,hz,d,u,r⟩ := f.close _ mx
  have e := h.obstacle law l f.mem hz
  rw [b] at e
  obtain ⟨U,w⟩ := Aspect.facing_at p e h.cap mi f.mem hz f.band f.size u r
  refine ⟨U,w.unit,?_⟩
  intro V hv j mj y my z' hz' q a₀ trigger
  have gap : ‖(S.L z).u-(S.L z').u‖ ≤ 65544*a B := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.L z).u (S.L x).u (S.L z').u,
      d,h.near _ mi _ mx _ hz',law.mono (h.pos _ mi) tb]
  have f₀ := change_axis pb p.pe (law.width ((h.pos _ mi).trans_le tb))
    (S.L z).unit (S.L z').unit gap q a₀
  exact fall p pb (w.tilt _ mj _ my f₀ (trigger.test pb ((h.pos _ mi).trans_le tb))) hv

end
end Voronoi.Scales
