import Voronoi.Incline.Coordinates
import Voronoi.Incline.Length

/-!
# The data required by the ordered graph argument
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

def width (C : Gauge) (r θ : ℝ) := 1000000000000000000000000*C.ε*r*θ

namespace Observation
variable {P : Book ι n}
variable (a₀ : Observation P.V P.L O N i j C.ε H X u r θ)
variable (B₀ : Bundle C P.V P.L P.f H U) (mi : i ∈ P.V)
variable (small : θ ≤ C.ε) (low : H ≤ θ) (north : ‖P.f.N-N‖ ≤ C.ε*θ)
variable (right : 0 ≤ inner ℝ u P.f.T)
variable (start : 64*P.lo k₀ ≤ θ) (stop : 32*θ ≤ P.hi k₀)
variable (sectioned : ∀ a, P.Z a = base P.f O (P.L a)) (gain : ∀ t, P.gain t = t/H)
include a₀ B₀ mi small low north right start stop sectioned gain

theorem contact (m : k = i ∨ k = j) (mk : k ∈ P.V) :
    ∃ t x ρ, P.Contact k₀ k X (width C r θ) t x ρ := by
  obtain ⟨t,x,ρ,ray,z,d,l,q⟩ := a₀.coordinates B₀ mi small low north right m
  have p := B₀.pos.trans_le low
  have s := mul_pos a₀.pos p
  refine ⟨_,_,_,ray,z,by linarith only [d,start],by linarith only [l,stop],?_,?_⟩
  · unfold width
    linarith only [mul_le_mul_of_nonneg_left q accurate.le,
      mul_le_mul_of_nonneg_right C.small s.le,mul_pos C.pos s]
  · rw [sectioned,gain,← mul_div_assoc,div_right_comm,le_div_iff₀ B₀.pos,width]
    have w := mul_le_mul_of_nonneg_left d (mul_pos C.pos s).le
    linarith only [w,a₀.position B₀ low m mk,mul_pos (mul_pos C.pos s) p]

theorem visit (mj : j ∈ P.V) (high : θ ≤ U) (atX : P.X k₀ i j = X)
    (w : P.width k₀ i j = width C r θ) : P.Visit k₀ i j := by
  have p := mul_pos (mul_pos C.pos a₀.pos) (B₀.pos.trans_le low)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [w,width]
    linarith only [p]
  · rw [Book.len,sectioned,sectioned,w,width]
    linarith only [p,a₀.length B₀ low mi mj high]
  · rw [atX,w]
    exact a₀.contact B₀ mi small low north right start stop sectioned gain (.inl rfl) mi
  · rw [atX,w]
    exact a₀.contact B₀ mi small low north right start stop sectioned gain (.inr rfl) mj
  · rw [atX,w,width]
    linarith only [p,a₀.short low]
  · rw [atX]
    exact a₀.tie
  intro k mk h g
  rw [atX]
  exact a₀.strict mk (fun e => h (congrArg P.route.label e)) (fun e => g (congrArg P.route.label e))

end Observation

end
end Voronoi.Incline
