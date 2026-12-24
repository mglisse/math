import Voronoi.Ledge.Bound

/-!
# Transferring the common bound to the angular rows
-/

namespace Voronoi.Ledge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

open Endpoint

variable {z : Setup f} {t₀ : Fin l₀ ↪o Fin h} {v₂ v₃ : Fin h}
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {names : ι × ι → Tape.Row s ℕ Unit} {t₁₀ : Fin l₀ → Fin h}
variable {B₀ C₀ : ℕ}

theorem angular_test (g₀ : Brace.Tools p) (space : Brace.Space m)
    (y : Bound χ n₀ (Joint.copies*Clip.cost) B₀)
    (l : 2*length n₀+4 ≤ h) (o : B₀*2 ≤ C₀)
    (t : Pupil.Team s I b ε n m L₀ g Q₁ rep a)
    (r : Pupil.Chosen f I) (d : Merger.Rows s I g U₀ rep) :
    (Pupil.plan s I rep a).Test none h C₀ := by
  intro ι _ E₀ names L₁ ref r₀ trial
  let k := Tripod.picks (length n₀) h l
  have v : Cheap E₀ (B₀*2) := by
    apply Tripod.cluster t trial k.cut
    intro V sub x₀ y₀ cl
    obtain ⟨c,z⟩ := Tripod.focus f (t.mem y₀.property)
    let w : Brace.Base s I g U₀ rep b ε V L₁ r₀ Joint.copies k c :=
      ⟨n,m,L₀,Q₁,a,names,ref,x₀,y₀,g₀,space,t,r,d,
       Rail.sub trial (OrderIso.refl _).toOrderEmbedding sub,cl,z⟩
    exact y.source (second w (by unfold length; omega)) (by unfold length; omega)
  exact fun w => (v w).trans (Nat.mul_le_mul_right _ o)

theorem angular_bound (g₀ : Brace.Tools p) (space : Brace.Space m)
    (y : Bound χ n₀ (Joint.copies*Clip.cost) B₀)
    (l : 2*length n₀+4 ≤ h) (o : B₀*2 ≤ C₀) (k₀ : ℕ) :
    Merger.ShortTest p m k₀ h C₀ := by
  intro S f s I b ε n L₀ g q U₀ rep a _ t r d
  exact angular_test g₀ space y l o t r d

end
end Voronoi.Ledge
