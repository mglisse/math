import Voronoi.Guard.Local

/-!
# Choosing between movement and the guarded diameter test
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)} {T : ℝ}

variable (p : Tuning P A H B K c M γ ρ)
include p

theorem rows_test (d : Table S z g ρ b T E) (w : Patch A H S) (a : Sites K ρ S z)
    (u : Joined S z 𝒢 ρ g) (V : Motion χ)
    (test : ∀ S : Sample R3 χ, Nearby.Window A H S → ∀ D : Series S S.d n R,
      Separate (4*K) γ ρ D → Sparse univ D.record q (f (levels S.n)))
    (pos : 1 ≤ R) (high : 400 < T) (gap : 100*R < T*(ρ/100)) (many : 2*(V.need+n) < b) :
    Sparse univ (fun x y => (x,y) ∈ E) q
      (2^b*(V.price V.need (levels S.n)+f (levels S.n))) := by
  have len : Fintype.card Bool * (V.need+n) < b := by simpa using many
  rw [show 2^b = Fintype.card Bool ^ b by simp]
  refine Sparse.steps (side d) len ?_ ?_
  · intro x y he t
    let e : ↥E := ⟨(x,y),he⟩
    exact ⟨_,e,d.hit t e,rfl⟩
  intro tag r
  cases tag
  · let h := fun t : Fin V.need => Count.tail r (Fin.castAdd n t)
    have mono : StrictMono h := fun _ _ e => (Count.tail r).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    refine ((moving d (fun _ m _ h => a.spread m h) V high h mono).grow (Nat.le_add_right _ _)).mono ?_
    exact fun _ _ e t => e.2 (Fin.castAdd n t).succ
  · let h := fun t : Fin n => Count.tail r (Fin.natAdd V.need t)
    have mono : StrictMono h := fun _ _ e =>
      (Count.tail r).strictMono (Nat.add_lt_add_left e _)
    refine ((widths p d w a u test pos gap h mono).grow (Nat.le_add_left _ _)).mono ?_
    exact fun _ _ e t => e.2 (Fin.natAdd V.need t).succ

def cost (V : Motion χ) (b : ℕ) (f : ℕ → ℕ) (h : ℕ) :=
  density (2^b*(V.price V.need h+f h))

omit p in
theorem slow (V : Motion χ) (b : ℕ) (h : Slow f) :
    Slow (cost V b f) :=
  ((Slow.const (2^b)).mul ((V.slow V.need).add h)).density

end
end Voronoi.Guard
