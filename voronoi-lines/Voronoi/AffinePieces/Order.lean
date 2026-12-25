import Voronoi.AffinePieces.Values

/-!
# Comparisons of two expressions
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

variable [Fintype ι] [LinearOrder ι]

theorem Pieces.lt (p : Pieces t W n b f) (q : Pieces t W m h g) (s : Ordered W t) :
    Stable W (b+h+n*m) (fun i x => decide (f i x < g i x)) := by
  obtain ⟨L,u,w⟩ := p.pair q
  have v := many L _ (fun z _ => crossing s z.1 z.2)
  rw [mul_one] at v
  refine (w.and (v.mono u)).map ?_
  rintro i ⟨⟨z,j,a,d⟩,r⟩ x mx y my
  have h := r z j x mx y my
  rw [a x mx,d x mx,a y my,d y my] at h
  simp only [Nat.cast_lt] at h
  simp only [h]

theorem Pieces.le (p : Pieces t W n b f) (q : Pieces t W m h g) (s : Ordered W t) :
    Stable W (h+b+m*n) (fun i x => decide (f i x ≤ g i x)) := by
  simpa only [← decide_not,not_lt] using
    (q.lt p s).map Bool.not

end
end Voronoi.AffinePieces
