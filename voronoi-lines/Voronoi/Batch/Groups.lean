import Voronoi.Batch.Leaves

/-!
# Counting one range at a time
-/

namespace Voronoi.Batch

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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

def Goal (p : Plot.Parameters χ) (o : Zone) (h n m : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f),
    levels S.n = h → ∀ I K₀, Listed s I o K₀ n → I.card ≤ K₀*m

def Solves (p : Plot.Parameters χ) (o : Zone) (r : ℕ) :=
  ∀ u, Agreement.Bound r u → ∃ v, Agreement.Bound r v ∧ ∀ h, Goal p o h (u h) (v h)

variable {zone : Zone}

theorem Goal.mono (z : Goal p zone h n m) (l : m ≤ N) : Goal p zone h n N :=
  fun _ a _ _ b => (z _ a _ _ b).trans (Nat.mul_le_mul_left _ l)

theorem large (y : Goal p .middle h n m) (z : Goal p .stable h n N)
    (eq : levels S.n = h) (clean : Shelter.Clean f)
    (b : Gate.Bundle s I K₀ n) (l : ∀ i ∈ I, Thin f margin i)
    (r : ∀ i ∈ I, Bend.Big f i) (a : File s I K₀) :
    I.card ≤ K₀*(m+N) := by
  let P (i) := f.H i ≤ cutoff*f.t i
  have t := filter_subset P I
  have x := filter_subset (fun i => ¬P i) I
  have a₁ := b.subset t
  have a₂ := b.subset x
  have g : Listed s (I.filter P) .middle K₀ n :=
    ⟨⟨a₁.sub,clean,a₁.band,fun _ e => l _ (t e),fun _ e =>
      ⟨r _ (t e),(mem_filter.mp e).2⟩⟩,a₁.long,fun e => by contradiction,fun _ => a.sub t⟩
  have k : Listed s (I.filter fun i => ¬P i) .stable K₀ n :=
    ⟨⟨a₂.sub,clean,a₂.band,fun _ e => l _ (x e),fun _ e =>
      (not_le.mp (mem_filter.mp e).2).le⟩,a₂.long,fun e => by contradiction,fun _ => a.sub x⟩
  rw [mul_add]
  exact (card_filter_add_card_filter_not P).symm.trans_le
    (Nat.add_le_add (y s eq _ _ g) (z s eq _ _ k))

end
end Voronoi.Batch
