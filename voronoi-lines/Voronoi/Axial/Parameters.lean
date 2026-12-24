import Voronoi.Axial.Spot

/-!
# Tolerance and separation for angular intervals
-/

namespace Voronoi.Axial

open Exponent Exponent.Nearest Exponent.Height
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {N O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {l₁ z₁ : Fin m → ℝ} {S : ι → Site R3} {G : ι → ι → Prop}

structure Parameters where
  fmt : Format
  δ : ℝ
  set : Settings fmt δ
  ε : ℝ
  pos : 0 < ε
  small : 16*ε ≤ δ
  D : ℝ
  length : 80000 ≤ D
  wide : (fmt.m:ℝ)*fmt.m < D
  K : ℝ
  gap : 1600*D ≤ K
  tilt : 8 ≤ ε*K

theorem parameters : Nonempty Parameters := by
  obtain ⟨F⟩ := exists_format
  obtain ⟨δ,T⟩ := settings F
  let ε := δ/16
  let D := (F.m:ℝ)*F.m + 80000
  let K := max (1600*D) (8/ε)
  have pd := T.pos
  have p : 0 < ε := by unfold ε; positivity
  exact ⟨F,δ,T,ε,p,by unfold ε; linarith,D,by
    unfold D
    linarith only [mul_self_nonneg (F.m:ℝ)],by unfold D; linarith,K,le_max_left _ _,
    by rw [mul_comm]; exact (div_le_iff₀ p).mp (le_max_right ..)⟩

structure Intervals (p : Parameters) (l₀ z₀ : Fin n → ℝ) : Prop where
  pos : ∀ k, 0 < l₀ k
  valid : ∀ k, l₀ k ≤ z₀ k
  gap : ∀ ⦃k j⦄, k < j → p.K*z₀ k ≤ l₀ j

namespace Parameters
variable (p : Parameters)
include p

theorem tiny : p.ε ≤ 1/100 := by
  have h := p.set.tiny
  unfold tol at h
  linarith only [h,p.small]

theorem le : p.ε ≤ p.δ := by linarith only [p.small,p.pos]

theorem large : 2 ≤ p.K := by linarith only [p.gap,p.length]
theorem pd : 0 < p.D := by linarith only [p.length]

def steps (p : Parameters) : ℕ := need p.fmt.count

theorem many : 1 ≤ p.steps := by unfold steps need halves; omega

end Parameters

namespace Intervals
variable {p : Parameters} (I : Intervals p l₀ z₀)
include I

theorem sub (t : Fin m ↪o Fin n) : Intervals p (l₀ ∘ t) (z₀ ∘ t) :=
  ⟨fun _ => I.pos _,fun _ => I.valid _,fun _ _ lt => I.gap (t.strictMono lt)⟩

theorem windows (cap : ∀ k, l₀ k ≤ 1) :
    Windows p.fmt (fun k => l₀ k/16) (fun k => p.D*z₀ k) := by
  have h (k) : 0 < z₀ k := (I.pos k).trans_le (I.valid k)
  have room (k) : 80000*(l₀ k/16) ≤ p.D*z₀ k := by
    linarith only [I.valid k,h k,mul_le_mul_of_nonneg_right p.length (h k).le]
  refine ⟨⟨fun k => by linarith only [I.pos k],fun k => by linarith only [cap k],?_,
    fun k => by linarith only [I.pos k,room k],?_⟩,room⟩
  · intro k
    linarith only [mul_lt_mul_of_pos_right p.wide (I.pos k),
      mul_le_mul_of_nonneg_left (I.valid k) p.pd.le,mul_pos p.pd (h k)]
  · intro k j lt
    linarith only [I.gap lt,mul_le_mul_of_nonneg_right p.gap (h k).le]

theorem earlier {k j : Fin n} (lt : k < j) : 2*z₀ k ≤ p.ε*(4*(l₀ j/16)) := by
  have h := (I.pos k).trans_le (I.valid k)
  linarith only [mul_le_mul_of_nonneg_right p.tilt h.le,mul_le_mul_of_nonneg_left (I.gap lt) p.pos.le]

end Intervals

end
end Voronoi.Axial
