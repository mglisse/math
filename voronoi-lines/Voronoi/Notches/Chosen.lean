import Voronoi.Notches.Ahead

/-!
# Keeping one observation for each short key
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

def Chosen (f : Model S p) (I : Finset (Finset S.label)) :=
  Set.InjOn (fun i => (f.R.short i,tick f i)) (↑I : Set _)

theorem choose (f : Model S p) (I : Finset (Finset S.label)) :
    ∃ J ⊆ I, Chosen f J ∧ units I f.R.short (tick f) = J.card := by
  let k i := (f.R.short i,tick f i)
  have w : (↑I : Set _).SurjOn k (I.image k) := by
    rw [coe_image]
    exact Set.surjOn_image ..
  obtain ⟨J,u,v,y⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ w
  refine ⟨J,coe_subset.mp u,v,Eq.trans ?_ ((congrArg Finset.card y.symm).trans (card_image_iff.mpr v))⟩
  unfold units
  apply congrArg Finset.card
  ext
  simp only [mem_image,k]

theorem Chosen.sub (a : Chosen f I) (j : J₁ ⊆ I) : Chosen f J₁ :=
  Set.InjOn.mono (coe_subset.mpr j) a

theorem Chosen.once (a : Chosen f I) (c : Family s I b ε K₀ n m)
    {β : Type} (q : Finset S.label → β) : (rows s I .middle b q).Once := by
  intro i mi j mj h v
  obtain ⟨r,_⟩ := Scalar.short.mp h
  have t := (Scalar.ordered mi mj).mp v.le
  have u := (Scalar.ordered mj mi).mp v.ge
  exact a mi mj (Prod.ext r (le_antisymm (c.monotone mi mj r t) (c.monotone mj mi r.symm u)))

theorem Chosen.increasing (a : Chosen f I) (c : Family s I b ε K₀ n m)
    (mi : i ∈ I) (mj : j ∈ I) (r : f.R.short i = f.R.short j)
    (v : stamp f .middle b i < stamp f .middle b j) : tick f i < tick f j := by
  refine lt_of_le_of_ne (c.monotone mi mj r v.le) ?_
  intro h
  exact v.ne (congrArg _ (a mi mj (Prod.ext r h)))

end
end Voronoi.Notches
