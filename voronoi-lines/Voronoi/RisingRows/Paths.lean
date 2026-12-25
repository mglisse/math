import Voronoi.RisingRows.Windows

/-!
# Joining three rows in two windows
-/

namespace Voronoi.RisingRows

open Finset Exponent Exponent.Count Exponent.Nearest HeightPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {a : ℝ} {h : Roof} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

variable {Y : Fin n → G.edge → E} {r : Fin n}

/-- The final row specifies the two inner terminal stations, each at
the least outward coordinate attained on its side in that row. -/
theorem Visits.paths (p : Visits G f a h Y) (codes : Codes E (9*q+6) m)
    (pos : 1 ≤ m) (many : steps q m ≤ n) :
    ∃ (i j k : Fin n) (b c u v : ℝ), i < j ∧ j < k ∧ a ≤ b ∧ -a ≤ c ∧
      PathTo G f a b c h Y i j ∧ PathTo G f a u v h Y j k ∧
      (∀ e, b ≤ inner ℝ ((G.A (G.l e)).foot (Y k e)) f.e) ∧
      (∀ e, c ≤ -inner ℝ ((G.B (G.m e)).foot (Y k e)) f.e) := by
  let L (i : Fin n) (e : G.edge) := inner ℝ ((G.A (G.l e)).foot (Y i e)) f.e
  let R (i : Fin n) (e : G.edge) := -inner ℝ ((G.B (G.m e)).foot (Y i e)) f.e
  obtain ⟨b,lb,ub⟩ := limit L (fun i j d e w => (p.ahead i j d e w).advance)
  obtain ⟨c,lc,uc⟩ := limit R (fun i j d e w => (p.ahead i j d e w).retreat)
  obtain ⟨u,lu⟩ := bound L
  obtain ⟨v,lv⟩ := bound R
  obtain ⟨s,w⟩ := p.paint codes u v
  choose t g using fun k => p.paint codes (b k) (c k)
  obtain ⟨i,j,k,ij,jk,eq,r⟩ := three s t (few G pos) many
  have ik := ij.trans jk
  obtain ⟨e,_⟩ := G.exists_edge
  have l := (p.inside i e).left.trans (ub i k ik e)
  have d := (neg_lt_neg (p.inside i e).right).trans (uc i k ik e)
  exact ⟨i,j,k,b k,c k,u,v,ij,jk,l.le,d.le,
    g k i j ij r (ub i k ik) (uc i k ik),w j k jk eq (lu j) (lv j),lb k,lc k⟩

end
end Voronoi.RisingRows
