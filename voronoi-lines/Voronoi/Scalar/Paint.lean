import Voronoi.Scalar.Time

/-!
# Fixing the signs and the two residues simultaneously
-/

namespace Voronoi.Scalar

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

structure Clock (s : Scene f) (I : Finset (Finset S.label)) (zone : Zone)
    (b : Frame R3) (ε : ℝ) (K₀ n : ℕ) : Prop extends Listed s I zone K₀ n where
  scalar : zone ≠ .stable
  aim : Setting f I zone b ε
  agree : Partner.Aligned f I
  same : ∀ i ∈ I, ∀ j ∈ I, color f zone b i = color f zone b j

theorem Clock.sub (c : Clock s I zone b ε K₀ n) (j : J₁ ⊆ I) :
    Clock s J₁ zone b ε K₀ n :=
  ⟨c.toListed.sub j,c.scalar,c.aim.sub j,fun _ m _ l => c.agree _ (j m) _ (j l),
   fun _ m _ l => c.same _ (j m) _ (j l)⟩

def colors : ℕ := 16*10^44*16*4

theorem select (a : Listed s I zone K₀ n) (h : zone ≠ .stable) :
    Sight.Select I colors (fun J => ∃ b ε, Clock s J zone b ε K₀ n) := by
  apply (Pointer.aim s a.toData).next
  rintro J j _ ⟨b,ε,x⟩
  apply (Partner.select f J).next
  intro L l _ g
  apply Sight.select ((card_le_univ (L.image (color f zone b))).trans
    (by simp : Fintype.card (Fin 16 × Fin (10^44)) ≤ 16*10^44))
  intro V v _ y
  exact ⟨b,ε,a.sub ((v.trans l).trans j),h,x.sub (v.trans l),
    fun _ m _ t => g _ (v m) _ (v t),y⟩

end
end Voronoi.Scalar
