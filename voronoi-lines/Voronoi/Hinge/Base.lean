import Voronoi.Hinge.Window

/-!
# One set of ordered scalar intervals for the whole graph
-/

namespace Voronoi.Hinge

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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {names : ι × ι → Tape.Row s β₁ Unit}
variable {t : Fin m → Fin h} {y₁ : ℝ} {a : Annuli m K}
variable {u₁ v₁ : Fin h} {H₀ B₀ : ℕ} {S₀ : Finset S.label → ℝ}
open Departure

structure Rack (f : Model S p) (zone : Zone) (b : Frame R3)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (r₀ : Fin h → ι × ι → I) : Prop where
  left : ∀ i, ∀ w ∈ E₀, L₁ w.1 ∈ (r₀ i w).val
  right : ∀ i, ∀ w ∈ E₀, L₁ w.2 ∈ (r₀ i w).val
  ahead : ∀ ⦃i j⦄, i < j → ∀ w ∈ E₀, ∀ z ∈ E₀,
    Ahead f zone b (r₀ i w).val (r₀ j z).val

def values (f : Model S p) (zone : Zone) (b : Frame R3)
    (E₀ : Finset (ι × ι)) (r₀ : Fin h → ι × ι → I) (i : Fin h) : Finset ℝ :=
  E₀.biUnion fun w => {stamp f zone b (r₀ i w).val,time f b (r₀ i w).val}

theorem member (f : Model S p) (zone : Zone) (b : Frame R3) (r₀ : Fin h → ι × ι → I)
    (i : Fin h) (m : a₀ ∈ E₀) :
    stamp f zone b (r₀ i a₀).val ∈ values f zone b E₀ r₀ i ∧
    time f b (r₀ i a₀).val ∈ values f zone b E₀ r₀ i :=
  ⟨mem_biUnion.mpr ⟨_,m,by simp⟩,mem_biUnion.mpr ⟨_,m,by simp⟩⟩

namespace Rack
variable (q₀ : Rack f zone b E₀ L₁ r₀)
include q₀

theorem side (i : Fin h) (m : a₀ ∈ E₀) (e : Bool) :
    L₁ (Endpoint.side e a₀) ∈ (r₀ i a₀).val := by
  cases e
  · exact q₀.left _ _ m
  exact q₀.right _ _ m

theorem apart (l : u ≠ v) (p₁ : a₀ ∈ E₀) (p₂ : c₀ ∈ E₀) :
    Apart f zone b (r₀ u a₀).val (r₀ v c₀).val :=
  (lt_or_gt_of_ne l).imp (fun t => q₀.ahead t _ p₁ _ p₂) (fun t => q₀.ahead t _ p₂ _ p₁)

omit q₀ in
theorem interval (d : Clock s I zone b ε K₀ n) (r₀ : Fin h → ι × ι → I)
    {w : Fin h} (l : y₁ ∈ values f zone b E₀ r₀ w) :
    ∃ z ∈ E₀, stamp f zone b (r₀ w z).val ≤ y₁ ∧ y₁ ≤ time f b (r₀ w z).val := by
  obtain ⟨z,a,mz⟩ := mem_biUnion.mp l
  have g : stamp f zone b (r₀ w z).val ≤ time f b (r₀ w z).val := by
    unfold time
    linarith only [(d.window (r₀ w z).property false).1,width_pos f (d.mem (r₀ w z).property) zone]
  simp only [mem_insert,mem_singleton] at mz
  exact ⟨z,a,by rcases mz with rfl|rfl <;> simp only [g,le_refl,and_self]⟩

theorem order (d : Clock s I zone b ε K₀ n) (t₀ : E₀.Nonempty) :
    Spacing.Ordered univ (values f zone b E₀ r₀) := by
  obtain ⟨a,m⟩ := t₀
  refine ⟨fun i _ => ⟨_,(member f zone b r₀ i m).1⟩,?_⟩
  intro i _ j _ l x hx y hy
  obtain ⟨u,mu,_,t⟩ := interval d r₀ hx
  obtain ⟨v,mv,w,_⟩ := interval d r₀ hy
  exact t.trans_lt ((upper (q₀.ahead l _ mu _ mv) (d.window (r₀ i u).property)
    (width_pos f (d.mem (r₀ i u).property) zone)).trans_le w)

end Rack

end
end Voronoi.Hinge
