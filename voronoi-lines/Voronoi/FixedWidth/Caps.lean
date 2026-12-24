import Voronoi.Exposure.Standard
import Voronoi.FixedWidth.Layers
import Voronoi.Paths.Affine

/-!
# Common direction and normal caps in one width range
-/

namespace Voronoi.FixedWidth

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
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

structure Thin (S : Sample R3 χ) (c H : ℝ) (a t : Finset S.label → ℝ) : Prop
    extends Measurements S a t where
  pos : 0 < H
  range : Range S a H
  small : ∀ i ∈ S.M, 64*a i ≤ c

def Directed (c : ℝ) (S : Sample R3 χ) :=
  ∃ H a t, Thin S c H a t ∧ Aligned S c ∧ Near S a

theorem directed (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (h : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ 1) :
    Guard.Bound (χ:=χ) (Directed c) := by
  refine by_normals p (narrow V P p h l) ?_ ?_
  · rintro S ⟨H,a,t,m,_⟩ i mi
    linarith only [m.toMeasurements.short mi,
      mul_le_mul_of_nonneg_right (m.small _ mi) (S.positive_r _ mi).le,
      mul_pos (m.pa _ mi) (S.positive_r _ mi)]
  rintro S ⟨H,a,t,m,d,v⟩ I sub cap bands
  exact ⟨H,a,t,⟨m.toMeasurements.sub sub,fun _ h => m.small _ (sub h),
    fun _ h _ x _ j => d _ (sub h) _ x _ (sub j),fun _ h => v _ (sub h),cap,bands⟩,
    m.pos,m.range.sub sub⟩

theorem thin (cost : Guard.Bound (χ:=χ) (Directed c)) (pc : 0 < c) (small : c ≤ 1) :
    Guard.Bound (χ:=χ) (fun S => ∃ H a t, Thin S c H a t) := by
  refine by_direction cost pc small ?_
  rintro S ⟨H,a,t,h⟩
  refine ⟨a,t,h.toMeasurements,h.small,?_⟩
  intro I sub N _ _ d v
  exact ⟨H,a,t,⟨(h.toMeasurements.sub sub).face N,h.pos,h.range.sub sub,
    fun _ m => h.small _ (sub m)⟩,d,v⟩

def oneRange : Rule where
  ok _ h M := ∃ H : ℝ, 0 < H ∧ ∀ i ∈ M, H ≤ h i ∧ h i ≤ 2*H
  sub f s := by
    obtain ⟨H,p,t⟩ := f
    exact ⟨H,p,fun _ m => t _ (s m)⟩

theorem bound : Guard.Bound (χ:=χ) oneRange.applies := by
  obtain ⟨V⟩ := Exposure.motions χ
  obtain ⟨P⟩ := Exposure.orientations χ
  let c := min 1 (P.atQ 0).δ / 128000000
  have v := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨e,g⟩ := le_min_iff.mp
    (show 128000000*c ≤ min 1 (P.atQ 0).δ by unfold c; linarith)
  obtain ⟨ε,η,J,p⟩ := Setup.make pc (by linarith only [pc,e])
  have hi := all_breadths V P (show 0 < c/64 by positivity)
  have lo := thin (directed V P p (by linarith only [pc,g]) e) pc p.cap
  refine lo.split hi ?_
  rintro S ⟨d,h,q,H,ph,w⟩
  obtain ⟨a,m,b⟩ := measurements q
  have r : Range S a H := by
    intro i mi
    rw [(b i mi).1]
    exact w _ mi
  let k := fun i => decide (64*a i ≤ c)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · left
    exact ⟨H,a,_,m.sub sub,ph,r.sub sub,fun _ h =>
      of_decide_eq_true ((mem_fiber.mp h).2.trans z)⟩
  right
  intro j u
  have m₀ : ¬64*a j ≤ c := fun x => z ((mem_fiber.mp u).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub u)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub u)).le

end
end Voronoi.FixedWidth
