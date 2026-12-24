import Voronoi.Incline.Count

/-!
# Keeping the first and last observations for the direction estimates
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

def inside (k : Fin n) : Fin (n+2) := k.succ.castSucc

theorem first_inside (k : Fin n) : 0 < inside k := by
  change 0 < k.val+1
  omega

theorem inside_last (k : Fin n) : inside k < Fin.last (n+1) := by
  change k.val+1 < n+1
  omega

theorem inside_mono : StrictMono (@inside n) :=
  fun _ _ h => Nat.succ_lt_succ h

variable {l₁ z₁ : Fin (n+2) → ℝ}

theorem scheduled [LinearOrder ι] (len : n = Bundle.needed) (pos : 0 < H)
    (low : ∀ k, H/2 ≤ l₁ k) (valid : ∀ k, l₁ k ≤ z₁ k) (cap : ∀ k, z₁ k ≤ C.ε)
    (gap : ∀ ⦃k j⦄, k < j → 2*C.K*z₁ k ≤ l₁ j)
    (sk : Nearest.Skew L) (size : V.card ≤ m) (ends : E ⊆ V ×ˢ V) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, Step V L O N e.1 e.2 C.ε H (l₁ k) (z₁ k)) :
    E.card ≤ cost m * V.card := by
  have start (k) := (half_pos pos).trans_le (low k)
  have stop (k) := (start k).trans_le (valid k)
  let r := Fin.last (n+1)
  have far : 0 < r := by change 0 < n+1; omega
  have large : 1000 ≤ C.K := by linarith only [C.room,C.long]
  have next (k j) (h : k < j) : 1000*z₁ k ≤ l₁ j := by
    linarith only [gap h,mul_le_mul_of_nonneg_right large (stop k).le,stop k]
  have I : Windows C H (l₁ r) (l₁ ∘ inside) (z₁ ∘ inside) := by
    refine ⟨⟨fun _ => half_pos (start _),?_,fun _ => cap _,?_⟩,?_,?_⟩
    · intro k
      simp only [Function.comp_apply]
      linarith only [start (inside k),valid (inside k)]
    · intro k j h
      simp only [Function.comp_apply]
      linarith only [gap (inside_mono h)]
    · intro k
      simp only [Function.comp_apply]
      linarith only [next _ _ (first_inside k),low 0,valid 0,pos]
    intro k
    simp only [Function.comp_apply]
    have w : C.D ≤ 2*C.K := by linarith only [C.room,C.long]
    exact (mul_le_mul_of_nonneg_right w (stop _).le).trans (gap (inside_last k))
  refine count I len pos ?_ (A:=z₁ r) ?_ (y:=z₁ 0) ?_ ?_ sk size ends ne
    (fun _ m => obs _ m 0) (fun _ m => obs _ m r) (fun _ m k => obs _ m (inside k))
  · linarith only [next _ _ far,low 0,valid 0,pos]
  · linarith only [cap r,C.tiny]
  · linarith only [next _ _ far,stop 0]
  intro k
  simp only [Function.comp_apply]
  linarith only [mul_le_mul_of_nonneg_left (gap (first_inside k)) C.pos.le,
    mul_le_mul_of_nonneg_right C.tilt (stop 0).le,stop 0]

def steps := Bundle.needed + 2

end
end Voronoi.Incline
