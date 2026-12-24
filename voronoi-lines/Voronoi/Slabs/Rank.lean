import Voronoi.Slabs.Steps

/-!
# Keeping separated short rows on all pairs at once
-/

namespace Voronoi.Slabs

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
open Voyage
variable {name : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}

def loss (m : ℕ) := 2^m*2

theorem Names.separate (a : Names f I name) (m : ℕ) :
    Sight.Select I (loss m) (fun J =>
      Spaced J f.R.short name (basic f) ((10:ℝ)^(m+1))) := by
  let c i := parity (name i)
  have w : Sight.Select I 2 (fun J => Spaced J f.R.short name (basic f) 10) := by
    apply Sight.select ((card_le_univ (I.image c)).trans (by simp))
    intro J j _ h i mi k mk y l
    have := show name i%2 = name k%2 from congrArg Fin.val (h _ mi _ mk)
    exact a.apart (j mi) (j mk) y (by omega)
  exact w.next fun _ _ _ l => l.more m

def key (f : Model S p) (name : Finset S.label → ℕ) (i) := (f.R.short i,name i)

structure Size (f : Model S p) (I : Finset (Finset S.label)) (name : Finset S.label → ℕ)
    (S₀ : Finset S.label → ℝ) : Prop where
  fixed : Knows I (key f name) S₀
  cost : ∀ i ∈ I, basic f i ≤ S₀ i
  small : ∀ i ∈ I, 10^10*S₀ i ≤ S.d i

theorem Names.scale (a : Names f I name) : ∃ S₀, Size f I name S₀ := by
  obtain ⟨r,h,v⟩ := Tickets.first I (key f name) (limit S)
  refine ⟨limit S ∘ r,⟨fun _ m _ l y => congrArg (limit S) (h m l y),?_,?_⟩⟩
  · intro i mi
    obtain ⟨mj,y,_⟩ := v i mi
    obtain ⟨w,z⟩ := Prod.mk.inj y
    exact a.close mi mj w.symm z.symm
  intro i mi
  change 10^10 * limit S (r i) ≤ _
  have g : limit S (r i) ≤ S.d i/10^10 := (v i mi).2.2
  linarith only [g]

end
end Voronoi.Slabs
