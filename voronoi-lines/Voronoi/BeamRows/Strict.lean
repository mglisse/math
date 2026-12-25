import Voronoi.BeamRows.Scale

/-!
# Uniform test size for two cones of escaping contacts
-/

namespace Voronoi.BeamRows

open Finset Exponent Exponent.Count Exponent.Nearest CenterSlice TiltedLevel RailSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {O : E} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

theorem strict (q : ℕ) :
    ∃ b, 0 < b ∧ ∀ {χ : Option ℕ} {S : Sample R3 χ} (G : TestGraph S q)
      {f : Frame R3} {O : R3} {Y : Fin b → G.edge → R3},
      Visits G f O Y → SixEdges.Blocks G := by
  obtain ⟨m,pos,c⟩ := Params.codes (9*q+6)
  refine ⟨RisingRows.words q m * choices q + 1,Nat.succ_pos _,?_⟩
  intro χ S G f O Y p
  let W (e : G.edge) : Params (9*q+6) :=
    ⟨⟨G.I,G.J,G.capL,G.capR,G.A,G.B,G.l e,G.m e⟩,f,O⟩
  choose t h using fun e => c (W e)
  obtain ⟨_,u,same⟩ := repeated (fun i e => t e (Y i e))
    (Nat.lt_succ_of_le (Nat.mul_le_mul_right (choices q) (RisingRows.few G pos)))
  apply p.blocks u
  intro e
  apply h e _ _ ⟨p.win _ _,p.left _ _,p.right _ _⟩
  exact congrFun ((same 0).trans (same _).symm) e

end
end Voronoi.BeamRows
