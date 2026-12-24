import Voronoi.Mount.Build
import Voronoi.Recursive.Paired

/-!
# Counting marks by one spatial test and the single-band test
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Time S}

/-- The spatial test uses m annuli and the single-band test uses b.
Only b + 1 + m are needed for the combined endpoint test. -/
theorem count (r : ℕ) (o : 1 ≤ K) (j : 1 ≤ J) (pack : Spatial.Packing E (2+1) n)
    (u : Spatial.Packing ((E × Data) × ℝ) (8*3+2) D)
    (q : Spatial.Packing ((E × Data) × ℝ) (8*(3*(16*max K J))+2) k)
    (x : Overlay.Realizes S.M (Guard.band S) E m J C)
    (local_test : ∀ {Y : Sample R3 χ} {F : Finset (Edge Y)} {P : ListData Y b K},
      levels Y.n = levels S.n → P.Valid F (D*2) → Cheap F h) :
    S.M.card ≤ (support S.M).card *
      Recursive.cliqueCost D (Grid.required k (b+1+m)) r
        (max (h*(2*1)) ((D*2)*C*(2*(n*2)))) (3*levels S.n) := by
  obtain ⟨p,t⟩ := prepare x
  have geo := p.divide o j pack t (L:=D*2) (b:=b) (h:=h)
    fun {i} _ _ => local_test (Y:=p.plan.block i) rfl
  have rank : Fintype.card S.label ≤ 2^levels S.n := by simpa only [card_univ] using S.rank_size
  have card : Fintype.card (Time S) ≤ 2^levels S.n := by
    rw [Fintype.card_fin]; exact levels_large _
  exact Recursive.paired_of_unique r (by norm_num) u
    (by linarith only [o,le_max_left K J]) q p.unique p.comparable (by omega)
    geo rank card (supported S) (small S) S.small S.M (fun _ m => full m)

end
end Voronoi.Mount
