import Voronoi.GainRows.Select

/-!
# One exponential for visits without a return
-/

namespace Voronoi.GainRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Mast Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {O : Z → R3} {T : Z → ℝ}
variable {name : Finset S.label → ℕ}

def Paid (p : Plot.Parameters (some d)) (h N : ℕ) :=
  ∃ b J, 3 ≤ b ∧ RunLists.Cost 0 h b J N ∧
    ∀ {S : Sample R3 (some d)} {f : Model S p} {s : Scene f} {w : s.Cell → ℕ}
      {I : Finset (Finset S.label)} {name : Finset S.label → ℕ}, Branches.Traversal w →
      Names f I name → Shelter.Clean f → Revisits.Free I (Again f name) →
      RunLists.Test I (w ∘ s.far) f.R.short (fun i j => name i = name j) h b J

theorem paid (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) :
    Needle.Uniform (Paid p) (Rate .height 1) := by
  obtain ⟨R,k,t⟩ := DuoRows.scale p H
  obtain ⟨D,r⟩ := Spatial.packing (R3 × ℝ) (100*(1000*R)+2)
  have g : RankRows.Setup R3 D 100 (1000*R) := ⟨by norm_num,by linarith only [t.large],r⟩
  let n₀ := Strips.steps D (length b)+3
  have big : 3 ≤ n₀ := Nat.le_add_left ..
  refine ⟨_,RunLists.price (.const n₀) (.const (charge b J)) 0,?_⟩
  intro h N low
  refine ⟨n₀,charge b J,big,⟨by omega,low⟩,?_⟩
  intro S f s w I name o a u v Z β _ V l E X _ q₀
  have g₀ : Sheets s I name X V l E w := ⟨a,u,v,o,q₀⟩
  exact graph cfg pc t (g₀.select t g (Nat.le_add_right ..))

end
end Voronoi.GainRows
