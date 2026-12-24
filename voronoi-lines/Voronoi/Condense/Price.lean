import Voronoi.Condense.Low

/-!
# A linear bound over the four colors of the pair
-/

namespace Voronoi.Condense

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
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon
open Glint
variable {k₁ : Finset S.label → Finset S.label} {t₁' : Finset S.label → R3}

theorem four {ι : Type} (I : Finset ι) (q : ι → Bool × Bool) (n : ℕ)
    (b : ∀ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, q i = q j) → J.card ≤ n) : I.card ≤ 4*n := by
  let T (c) := I.filter fun i => q i = c
  have v (c) (_ : c ∈ univ) : (T c).card ≤ n :=
    b _ (filter_subset _ _) fun _ m _ l => (mem_filter.mp m).2.trans (mem_filter.mp l).2.symm
  have g : I ⊆ univ.biUnion T :=
    fun i m => mem_biUnion.mpr ⟨q i,mem_univ _,mem_filter.mpr ⟨m,rfl⟩⟩
  exact (card_le_card g).trans ((Storage.union_card_le _ _ v).trans_eq (by simp))

def long (s : Scene f) (e : Bool) (i : Finset S.label) := (f.R.long e i,s.coarse i)

theorem spread (u : Cost χ h m) (t : levels S.n = h)
    (c : Listed s I zone K₀ n) (v : Spread f I (long s e)) :
    I.card ≤ K₀ * (4*m) := by
  rw [mul_left_comm]
  apply four I (color s e)
  intro J j a
  apply u (e:=e) t (c.sub j)
  intro i mi k mk d b l
  exact ⟨a i mi k mk,v (j mi) (j mk) (Prod.ext d b) l⟩

theorem prepared (u : Cost χ h m) (t : levels S.n = h)
    (c : Listed s I zone K₀ n) (e : Bool) :
    Prepared f I (long s e) (K₀ * (4*m)) := by
  obtain ⟨J,j,v,b⟩ := choose f c.mem (long s e)
  exact ⟨J,j,spread u t (c.sub j) v,b⟩

end
end Voronoi.Condense
