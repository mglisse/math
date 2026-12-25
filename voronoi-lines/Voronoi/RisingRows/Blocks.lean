import Voronoi.RisingRows.Paths

/-!
# A single slice of centers orders both sides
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

theorem Visits.blocks (p : Visits G f a h Y) (codes : Codes E (9*q+6) m)
    (pos : 1 ≤ m) (many : steps q m ≤ n) : SixEdges.Blocks G := by
  obtain ⟨i,j,k,b,c,u,v,ij,_,l,r,t,s,x,y⟩ := p.paths codes pos many
  obtain ⟨w,_,minH⟩ := exists_min_image univ (fun e => inner ℝ (Y j e) f.N) univ_nonempty
  have high := Roof.base_le (p.inside j w).left.le (p.inside j w).highLeft.le
  choose Z g using fun e => fill (t e) (s e) high
    (p.ahead i j ij e w).rise.le (minH e (mem_univ _)) (x e) (y e)
  exact ⟨_,CenterSlice.blocks (Roof.retain high l) (Roof.retain high r) (V:=G.edges) (Z:=Z) (fun e _ => g e)⟩

/-- The number of rows depends only on the number of tested labels. -/
theorem strict (q : ℕ) :
    ∃ b, 0 < b ∧ ∀ {χ : Option ℕ} {S : Sample R3 χ} (G : TestGraph S q)
      {f : Frame R3} {a : ℝ} {h : Roof} {Y : Fin b → G.edge → R3},
      Visits G f a h Y → SixEdges.Blocks G := by
  obtain ⟨m,pos,c⟩ := codes (9*q+6)
  refine ⟨steps q m,Nat.succ_pos _,?_⟩
  intro χ S G f a h Y p
  exact p.blocks c pos le_rfl

end
end Voronoi.RisingRows
