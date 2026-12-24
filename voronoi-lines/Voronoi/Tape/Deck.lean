import Voronoi.Tape.Index

/-!
# Trio counts and band estimates on the selected set
-/

namespace Voronoi.Tape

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
open Batch Suffix
variable {zone : Zone} {b₁ C₁ D₂' : ℕ} {β₁ γ₁ τ : Type}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

section

variable {α ι : Type} {L : Finset ι} {a : Trio ι α} {p : ι → τ} {r : L → β₁}

def trio (a : Trio ι α) (L : Finset ι) : Trio L α :=
  ⟨a.x ∘ Subtype.val,a.y ∘ Subtype.val,a.z ∘ Subtype.val⟩

theorem valid (w : a.Valid L) : (trio a L).Valid univ := by
  refine ⟨fun i _ j _ h => Subtype.ext (w.1 i.property j.property h),?_⟩
  exact fun _ _ => w.2 _ (Subtype.property _)

theorem pulled {o : Suffix.Role} (a : Trio ι α) (i : L) :
    (trio a L).pair o i = a.pair o i.val := by
  rcases o with _|(_|_) <;> rfl

theorem image_le [DecidableEq β₁] (z : ι → β₁) (L : Finset ι) :
    (univ.image (fun i : L => z i.val)).card ≤ (L.image z).card := by
  apply card_le_card
  intro x m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem z i.property

theorem preserve (a : Trio ι α) [DecidableEq ι] (J : Finset L) :
    a.width (J.image Subtype.val) = (trio a L).width J := by
  rw [Trio.width,Trio.width,image_image,image_image,image_image]
  rfl

theorem localize [DecidableEq ι] (x : a.Local L p n)
    (same : ∀ i j, r i = r j → p i.val = p j.val) :
    (trio a L).Local univ r n := by
  intro J _ h
  have sub : J.image Subtype.val ⊆ L := by
    intro x m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact i.property
  have cond : ∀ i ∈ J.image Subtype.val, ∀ j ∈ J.image Subtype.val, p i = p j := by
    intro i a j b
    obtain ⟨k,u,rfl⟩ := mem_image.mp a
    obtain ⟨l,v,rfl⟩ := mem_image.mp b
    exact same k l (h _ u _ v)
  have z := x _ sub cond
  rwa [card_image_of_injective _ Subtype.val_injective,preserve] at z

end

end
end Voronoi.Tape
