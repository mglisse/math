import Voronoi.Incline.Visit

/-!
# Windows inside the two reserved observations
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {k₀ : Fin n}

structure Windows (C : Gauge) (H U : ℝ) (l₀ z₀ : Fin n → ℝ) : Prop where
  bands : Bands C (fun k => l₀ k/2) z₀
  low : ∀ k, 64*H ≤ l₀ k
  high : ∀ k, C.D*z₀ k ≤ U

namespace Windows
variable (I : Windows C H U l₀ z₀)
include I

theorem sub (e : Fin m ↪o Fin n) : Windows C H U (l₀ ∘ e) (z₀ ∘ e) :=
  ⟨I.bands.sub e,fun _ => I.low _,fun _ => I.high _⟩

theorem valid (B₀ : Bundle C V L f H U) (diff : ∀ ⦃i j⦄, i ∈ V → j ∈ V → i ≠ j → (L i).u ≠ (L j).u)
    (O : R3) (Y : Fin n → ι → ι → R3) (a : Fin n → ι → ι → ℝ) :
    let Z := fun i => base f O (L i)
    let P : Book ι n := ⟨V,L,Z,f,fun k => l₀ k/2/32,fun k => C.D*z₀ k,Y,a,Route.single V Z,
      spreadLimit C H U,fun t => t/H⟩
    P.Valid := by
  intro Z P
  refine ⟨I.bands.spans,fun _ => I.bands.high _,fun i _ => base_on f O (L i),
    fun _ _ e => congrArg L e,diff,B₀.positive,
    B₀.maxSpread.trans (by linarith only [C.small,C.pos]),fun _ mi => B₀.cap mi,?_,
    I.bands.room,rising H,?_,?_⟩
  · intro k i mi
    change |inner ℝ (L i).u f.N| ≤ accuracy*(l₀ k/2/32)
    linarith only [B₀.tilt mi,mul_le_mul_of_nonneg_right
      (by linarith only [C.small,C.pos] : 100*C.ε ≤ accuracy) B₀.pos.le,
      mul_le_mul_of_nonneg_left (I.low k) accurate.le]
  · intro k t ht
    have low : l₀ k / 2 / 32 ≤ t := ht.1
    exact B₀.allowance (by linarith only [low,I.low k]) (ht.2.trans (I.high k))
  intro t
  exact .inr fun _ _ mi mj => flat f O (B₀.half mi) (B₀.half mj)

end Windows

def OnSide (V : Finset ι) (L : ι → Site R3) (O N : R3) (i j : ι)
    (C : Gauge) (H s t : ℝ) (f : Frame R3) :=
  ∃ X u r θ, Observation V L O N i j C.ε H X u r θ ∧ θ ∈ Set.Icc s t ∧ 0 ≤ inner ℝ u f.T

end
end Voronoi.Incline
