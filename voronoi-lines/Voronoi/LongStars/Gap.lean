import Voronoi.StarTurns.Count
import Voronoi.NamedPrice.Split

/-!
# Parameters for all long chords with a specified threshold
-/

namespace Voronoi.LongStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {f : Frame R3}
variable {w : Finset S.label → ℝ} {code : Finset S.label → S.label → Bool}
variable {g : Chords.RayGrid} {P₀ : S.label × S.label → Prop}

structure Setup (d : ℕ) (c R ε : ℝ) where
  grid : Chords.RayGrid
  δ : ℝ
  pos : 0 < δ
  b : ℕ
  J : ℕ
  G : ℝ
  M : ℝ
  cfg : StationRows.Setup d b J M G δ
  gap : ℝ
  high : M ≤ gap
  wide : StarSelect.Wide gap R ε
  margin : 2000 ≤ c*gap

theorem setup (d : ℕ) (pc : 0 < c) (pe : 0 < ε) (R : ℝ) : Nonempty (Setup d c R ε) := by
  obtain ⟨n,f,g⟩ := mesh R3 1 (by norm_num : (0:ℝ) < 1/100)
  obtain ⟨δ,M,G,p,t⟩ := StationRows.setup
  obtain ⟨b,J,r⟩ := t d
  let H := max (max M R) (max (2/ε) (2000/c))
  obtain ⟨⟨a,u⟩,s,v⟩ := show (M ≤ H ∧ R ≤ H) ∧ 2/ε ≤ H ∧ 2000/c ≤ H by
    exact ⟨max_le_iff.mp (le_max_left ..),max_le_iff.mp (le_max_right ..)⟩
  exact ⟨⟨⟨n,f,g⟩,δ,p,b,J,G,M,r,H,a,⟨by linarith only [a,r.big],u,
    (div_le_iff₀' pe).mp s⟩,(div_le_iff₀' pc).mp v⟩⟩

namespace Setup
variable (p : Setup d c R ε)

def entries := StarTurns.rows p.grid p.b
def rows := Fintype.card Bool * p.entries+1
def cost (L : ℕ) :=
  LocalTilt.price p.rows (Fintype.card Bool) (StarTurns.charge p.grid p.b p.J L)

theorem one : 1 ≤ p.gap := one_le_two.trans p.wide.high

end Setup

end
end Voronoi.LongStars
