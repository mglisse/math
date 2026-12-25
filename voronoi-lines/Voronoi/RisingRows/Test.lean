import Voronoi.RisingRows.Recorded

/-!
# A uniform number of recorded rows suffices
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

open Exposure Filter
open scoped Topology

variable {S : Sample R3 (some d)} {G : TestGraph S q} {f : Frame R3}
variable {W : Fin n → G.edge → Finset S.label}

def Test (d q b : ℕ) :=
  ∀ {S : Sample R3 (some d)} (G : TestGraph S q)
    {f : Frame R3} {a : ℝ} {h : Roof} {n : ℕ} {W : Fin n → G.edge → Finset S.label},
    b ≤ n → Observed G f a h W → SixEdges.Blocks G

theorem test (d q : ℕ) : ∃ b, 0 < b ∧ Test d q b := by
  obtain ⟨m,pos,s⟩ := strict q
  refine ⟨m+loss d (cap q),by omega,?_⟩
  intro S G f a h n W many p
  obtain ⟨t,c⟩ := p.clean many
  obtain ⟨Y,g,r⟩ := realize p.perturb
  let Z (i : Fin m) (e : G.edge) := point Y G (W (t i) e) e
  have v : Visits (r.move G) f a h Z :=
    ⟨g.pick t,fun i e => r.win (G:=G) (e:=e) (c i e)⟩
  exact s (r.move G) v

end
end Voronoi.RisingRows
