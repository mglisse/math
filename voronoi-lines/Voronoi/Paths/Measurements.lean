import Voronoi.Paths.Answer
import Voronoi.Paths.Levels

/-!
# The three scales and the directions at each witness
-/

namespace Voronoi.Paths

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

structure Measurements (S : Sample R3 χ) (a t : Finset S.label → ℝ) : Prop where
  pa : ∀ i ∈ S.M, 0 < a i
  pt : ∀ i ∈ S.M, 0 < t i
  size : ∀ i ∈ S.M, S.d i = t i*a i
  band : ∀ i ∈ S.M, Aspect.BandAt S.L 1 (a i) i (S.X i) (S.d i)

structure Growth (S : Sample R3 χ) (K : ℝ) (a t : Finset S.label → ℝ) : Prop where
  width : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ S.d j → 2*(a i*S.d i) ≤ a j*S.d j
  time : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ S.d j → 2*t i ≤ t j

theorem Growth.sub (g : Growth S K a t) (h : I ⊆ S.M) :
    Growth (S.within I h) K a t :=
  ⟨fun _ m _ b => g.width _ (h m) _ (h b), fun _ m _ b => g.time _ (h m) _ (h b)⟩

namespace Measurements
variable (p : Measurements S a t)
include p

theorem sub (b : I ⊆ S.M) : Measurements (S.within I b) a t :=
  ⟨fun _ h => p.pa _ (b h),fun _ h => p.pt _ (b h),fun _ h => p.size _ (b h),
    fun _ h => p.band _ (b h)⟩

theorem one (m : i ∈ S.M) :
    Aspect.Band (S.within {i} (singleton_subset_iff.mpr m)) 1 (a i) := by
  intro j u
  have e : j = i := mem_singleton.mp u
  rw [e]
  exact p.band _ m

theorem short (m : i ∈ S.M) : S.d i ≤ 2*a i*S.r i :=
  (p.one m).short (mem_singleton_self i)

theorem direction (m : i ∈ S.M) :
    ∃ V, ‖V‖ = 1 ∧ ∀ x ∈ i, Bundle.gap (S.L x).u V ≤ 3*a i :=
  (p.one m).direction (p.pa _ m) (mem_singleton_self i)

theorem face (N : R3) : Measurements (Bundle.orient S N) a t := by
  refine ⟨p.pa,p.pt,p.size,?_⟩
  intro i m
  exact (Aspect.Band.face (p.one m) N) i (mem_singleton_self i)

theorem across (m : i ∈ S.M) (h : x ∈ i) (l : y ∈ i) :
    ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ a i*S.d i := by
  change ‖Height.h (S.L x).u (S.Q i y-(S.L x).foot (S.X i))‖ ≤ _
  rw [Bundle.residual]
  exact (p.band _ m).2 _ h _ l

end Measurements

def Near (S : Sample R3 χ) (a : Finset S.label → ℝ) :=
  ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, ‖(S.L x).u-(S.L y).u‖ ≤ 8*a i

structure Group (S : Sample R3 χ) (c J : ℝ) (a t : Finset S.label → ℝ)
    : Prop extends Measurements S a t where
  small : ∀ i ∈ S.M, 64*a i ≤ c
  dir : Aligned S c
  near : Near S a
  cap : Common S c
  bands : BandGap J S

theorem Group.sub (p : Group S c J a t) (b : I ⊆ S.M) :
    Group (S.within I b) c J a t :=
  ⟨p.toMeasurements.sub b,fun _ h => p.small _ (b h),
    fun _ h _ hx _ l => p.dir _ (b h) _ hx _ (b l),fun _ h => p.near _ (b h),
    fun _ h _ hx _ l => p.cap _ (b h) _ hx _ (b l),fun _ h _ l => p.bands _ (b h) _ (b l)⟩

theorem Group.obstacle (p : Group S c J a t)
    (l : 128000000*c ≤ 1) (m : i ∈ S.M) (h : x ∈ i) :
    Aspect.AtMark S (S.L x).u (32*a i) c i := by
  have pa := p.pa _ m
  refine ⟨by positivity,by linarith only [p.small _ m],(S.L x).unit,?_,?_,?_⟩
  · intro y hy
    linarith only [p.near _ m _ hy _ h,pa]
  · intro z hz y hy
    exact ((p.band _ m).2 _ hz _ hy).trans
      (mul_le_mul_of_nonneg_right (by linarith only [pa]) (S.positive_d _ m).le)
  obtain ⟨z,hz,y,hy,b⟩ := (p.band _ m).1
  refine ⟨z,hz,y,hy,le_trans ?_ b⟩
  linarith only [mul_le_mul_of_nonneg_right l (mul_pos pa (S.positive_d _ m)).le]

end
end Voronoi.Paths
