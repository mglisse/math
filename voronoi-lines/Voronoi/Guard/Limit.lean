import Voronoi.Guard.Both

/-!
# The common graph of intervals of groups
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

theorem limit (V : Motion χ) (w₀ : Patch A H S) (a : Sites K ρ S z)
    (u : Joined S z 𝒢 ρ g) (rank : Anchors.Ranks 𝒢 0 w)
    (test : ∀ q (S : Sample R3 χ), Nearby.Window A H S → ∀ D : Series S S.d n R,
      Separate (4*K) γ ρ D → Sparse univ D.record q (f (levels S.n)))
    (pos : 1 ≤ R) (high : 400 < T) (gap : 100*R < T*(ρ/100)) (many : 2*(V.need+n) < b)
    (pack : Spatial.Packing (R3 × ℝ) ((2+2/(ρ/100))*512/(ρ/100)) D)
    (pk : Spatial.Packing (R3 × ℝ) (64*T+2) k) :
    Timeline.Limit univ (Timeline.contract (w ∘ place S z ∘ g) (occurrences S.M))
      (Anchors.amount (D*2+1) k (b+1)) (cost V b f (levels S.n)) := by
  rintro E _ ⟨r,m,l⟩
  rcases E.eq_empty_or_nonempty with rfl|ne
  · intro l; simp
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr ne
  choose i mi xi using fun t e => mem_image.mp (m t e)
  have inside (t) (e : E) : i t e ∈ S.M := (mem_occurrences.mp (mi t e)).1
  have t : Nonempty (Table S z g ρ b T E) := by
    refine u.select (h:=i) pack pk (by linarith only [high]) (by linarith only [pos,gap])
      (by simp) rank inside (fun t e => Sample.hit (mi t e)) ?_
    exact fun t u lt e c => (xi t e).trans_lt ((l _ _ lt e c).trans_eq (xi _ _).symm)
  obtain ⟨d⟩ := t
  exact cheap (rows_test p d w₀ a u V (q:=levels S.n) (test _)
    pos high gap many) S.rank_size (fun _ r => r)

end
end Voronoi.Guard
