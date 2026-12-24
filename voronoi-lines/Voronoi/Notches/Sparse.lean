import Voronoi.Notches.Paint

/-!
# Choosing a common color before listing the short keys
-/

namespace Voronoi.Notches

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}

def paint (f : Model S p) (b : Frame R3) (m : ℕ) (i : Finset S.label) :=
  (shade (m+4) (tick f i),shade (10^120) (mesh (radix f i) (ordinate f b i)))

def colors (m : ℕ) := (m+4+1)*(10^120+1)

structure Family (s : Scene f) (I : Finset (Finset S.label)) (b : Frame R3)
    (ε : ℝ) (K₀ n m : ℕ) : Prop extends Clock s I .middle b ε K₀ n where
  match_color : ∀ i ∈ I, ∀ j ∈ I, paint f b m i = paint f b m j

theorem Family.sub (c : Family s I b ε K₀ n m) (j : J₁ ⊆ I) :
    Family s J₁ b ε K₀ n m :=
  ⟨c.toClock.sub j,fun _ u _ v => c.match_color _ (j u) _ (j v)⟩

theorem select (c : Clock s I .middle b ε K₀ n) (m : ℕ) :
    Sight.Select I (colors m) (fun J => Family s J b ε K₀ n m) := by
  apply Sight.select ((card_le_univ (I.image (paint f b m))).trans (by simp [colors]))
  exact fun _ j _ a => ⟨c.sub j,a⟩

def gap (m : ℕ) := Ticks.pow16 ((m+4:ℕ) : ℤ)

theorem gap_le (m : ℕ) : 10^4 ≤ gap m :=
  le_trans (b:=Ticks.pow16 4) (by norm_num [Ticks.pow16]) (Ticks.grow (by omega))

theorem Family.sparse (c : Family s I b ε K₀ n m) (mi : i ∈ I) (mj : j ∈ I)
    (l : tick f i < tick f j) : gap m * normed f i < normed f j :=
  scale (c.mem mi) (c.mem mj) (m:=m+4) (Prod.mk.inj (c.match_color i mi j mj)).1 l

end
end Voronoi.Notches
