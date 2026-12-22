import Voronoi.Scales.Packing
import Voronoi.Scales.Extend
import Voronoi.Aspect.Caps

/-!
# Transverse bounds at an individual mark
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

structure Marks (S : Sample R3 χ) (τ : ℝ) (a : ℝ → ℝ) (t : Finset S.label → ℝ) : Prop where
  pos : ∀ i ∈ S.M, 0 < t i
  size : ∀ i ∈ S.M, S.d i = diam a (t i)
  band : ∀ i ∈ S.M, Aspect.BandAt S.L τ (a (t i)) i (S.X i) (S.d i)

namespace Marks
variable (p : Marks S τ a t)
include p

theorem sub (b : I ⊆ S.M) : Marks (S.within I b) τ a t :=
  ⟨fun _ h => p.pos _ (b h),fun _ h => p.size _ (b h),fun _ h => p.band _ (b h)⟩

theorem one (m : i ∈ S.M) :
    Aspect.Band (S.within {i} (singleton_subset_iff.mpr m)) τ (a (t i)) := by
  intro j u
  have e : j = i := mem_singleton.mp u
  rw [e]
  exact p.band _ m

theorem short (m : i ∈ S.M) : S.d i ≤ 2*a (t i)*S.r i :=
  (p.one m).short (mem_singleton_self i)

theorem direction (m : i ∈ S.M) (h : 0 < a (t i)) :
    ∃ V, ‖V‖ = 1 ∧ ∀ x ∈ i, Bundle.gap (S.L x).u V ≤ 3*a (t i) :=
  (p.one m).direction h (mem_singleton_self i)

theorem face (N : R3) : Marks (Bundle.orient S N) τ a t := by
  refine ⟨p.pos,p.size,?_⟩
  intro i m
  exact (Aspect.Band.face (p.one m) N) i (mem_singleton_self i)

theorem across (m : i ∈ S.M) (h : x ∈ i) (l : y ∈ i) :
    ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ a (t i)*S.d i := by
  change ‖Height.h (S.L x).u (S.Q i y-(S.L x).foot (S.X i))‖ ≤ _
  rw [Bundle.residual]
  exact (p.band _ m).2 _ h _ l

end Marks

def CloseDirs (S : Sample R3 χ) (a : ℝ → ℝ) (t : Finset S.label → ℝ) :=
  ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, ‖(S.L x).u-(S.L y).u‖ ≤ 8*a (t i)

structure Group (S : Sample R3 χ) (c τ J : ℝ) (a : ℝ → ℝ) (t : Finset S.label → ℝ)
    : Prop extends Marks S τ a t where
  small : ∀ i ∈ S.M, 64*a (t i) ≤ c
  dir : Aligned S c
  near : CloseDirs S a t
  cap : Common S c
  bands : BandGap J S

theorem Group.sub (p : Group S c τ J a t) (b : I ⊆ S.M) :
    Group (S.within I b) c τ J a t :=
  ⟨p.toMarks.sub b,fun _ h => p.small _ (b h),
    fun _ h _ hx _ l => p.dir _ (b h) _ hx _ (b l),fun _ h => p.near _ (b h),
    fun _ h _ hx _ l => p.cap _ (b h) _ hx _ (b l),fun _ h _ l => p.bands _ (b h) _ (b l)⟩

theorem Group.obstacle (p : Group S c τ J a t) (law : Law K a)
    (l : 128000000*c ≤ τ) (m : i ∈ S.M) (h : x ∈ i) :
    Aspect.AtMark S (S.L x).u (32*a (t i)) c i := by
  have pa := law.pos (p.pos _ m)
  refine ⟨by positivity,by linarith only [p.small _ m],(S.L x).unit,?_,?_,?_⟩
  · intro y hy
    linarith only [p.near _ m _ hy _ h,pa]
  · intro z hz y hy
    exact ((p.band _ m).2 _ hz _ hy).trans
      (mul_le_mul_of_nonneg_right (by linarith only [pa]) (S.positive_d _ m).le)
  obtain ⟨z,hz,y,hy,b⟩ := (p.band _ m).1
  refine ⟨z,hz,y,hy,le_trans ?_ b⟩
  linarith only [mul_le_mul_of_nonneg_right l (mul_pos pa (S.positive_d _ m)).le]

structure Prepared (S : Sample R3 χ) (c τ J : ℝ) (g : Frame K A₀) (t : Finset S.label → ℝ)
    : Prop extends Group S c τ J g.a t where
  all : ∀ x, (S.L x).u ∈ A₀
  equal : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    g.axis (t i) (S.L x).u = g.axis (t i) (S.L y).u

end
end Voronoi.Scales
