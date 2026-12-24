import Voronoi.Hinge.Turn

/-!
# The same panel of scalar observations works for either role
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
variable {d' : Annuli m space}

def Ordered (f : Model S p) (zone : Zone) (b : Frame R3)
    (E₀ : Finset (ι × ι)) (r₀ : Fin h → ι × ι → I) (a : Bool) :=
  ∀ ⦃i j⦄, (if a then i < j else j < i) → ∀ A ∈ E₀, ∀ B ∈ E₀,
    Ahead f zone b (r₀ i A).val (r₀ j B).val

structure Chart (f : Model S p) (zone : Zone) (b : Frame R3)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (r₀ : Fin h → ι × ι → I) (c : Frame R3) : Prop where
  order : Ordered f zone b E₀ r₀ true ∨ Ordered f zone b E₀ r₀ false
  table : ∀ e, Vane.Table E₀ (Kite.angles f e c r₀)
  tilt : ∀ e i, ∀ A ∈ E₀, ∀ B ∈ E₀,
    Vane.Tilt c (S.L (L₁ B.1)) (Kite.angles f e c r₀ i A) ∧
    Vane.Tilt c (S.L (L₁ B.2)) (Kite.angles f e c r₀ i A)
  width : ∀ e i, ∀ A ∈ E₀, Pointer.width f zone (r₀ i A).val ≤ Kite.angles f e c r₀ i A

theorem Chart.flight (z : Chart f zone b E₀ L₁ r₀ c) : Kite.Flight f zone b E₀ r₀ := by
  intro i j k l r A p C q
  exact z.order.imp (fun g => g (i:=i) (j:=j) l _ q _ p) (fun g => g (i:=k) (j:=j) r _ q _ p)

theorem Chart.room (z : Chart f zone b E₀ L₁ r₀ c)
    (g₀ : Tripod.Tools p) (sub : I ⊆ S.M) (e : Bool) (i : Fin h) (p₁ : a₀ ∈ E₀) :
    10^7*Rim.size s (r₀ i a₀).val ≤ accuracy*(S.r (r₀ i a₀).val*Kite.angles f e c r₀ i a₀) :=
  Tripod.own s g₀ (sub (r₀ i a₀).property) zone
    (by linarith only [z.width e i _ p₁,(z.table e).pos i _ p₁])

namespace Anchor
variable (q₀ : Anchor f zone b E₀ L₁ r₀ u t d' y₁ a₀ c)
variable (d : Clock s I zone b ε K₀ n)
include q₀ d

theorem table (e : Bool) : Vane.Table E₀ (Kite.angles f e c (r₀ ∘ t)) := by
  refine ⟨?_,fun _ _ _ => q₀.focus.small (d.mem (r₀ _ _).property) e,?_⟩
  · intro i A h
    exact (width_pos f (d.mem (r₀ (t i) A).property) zone).trans_le (q₀.low d i h e).1
  intro i j l A p C q
  have v := mul_le_mul_of_nonneg_left (q₀.upper d i p e) Vane.positive.le
  have y := (mul_le_mul_of_nonneg_right (show 1000*Vane.rate ≤ space from le_max_right ..)
    ((d'.lo_pos i).trans_le (d'.valid _)).le).trans (d'.gaps l)
  change Vane.rate*Kite.angle f e c (r₀ (t i) A).val ≤ Kite.angle f e c (r₀ (t j) C).val
  linarith only [y,v,(q₀.low d j q e).2,d'.lo_pos j]

theorem chart (g₀ : Tripod.Tools p) : Chart f zone b E₀ L₁ (r₀ ∘ t) c := by
  refine ⟨?_,q₀.table d,?_,fun e i _ h => (q₀.low d i h e).1⟩
  · exact q₀.order.imp (fun h _ _ l => q₀.ahead (h l)) (fun h _ _ l => q₀.ahead (h l))
  intro e i A p C q
  have z := mul_le_mul_of_nonneg_left (q₀.low d i p e).2 accurate.le
  have t₀ : 100*(Pointer.width f zone (r₀ u C).val + Kite.angle f false c (r₀ u C).val) ≤
      accuracy*Kite.angle f e c (r₀ (t i) A).val := by
    linarith only [z,precise d' i,q₀.widths d q,q₀.near _ q,d'.core_pos]
  exact ⟨q₀.focus.tilt g₀ (d.mem (r₀ u C).property) (q₀.left _ _ q) zone t₀,
    q₀.focus.tilt g₀ (d.mem (r₀ u C).property) (q₀.right _ _ q) zone t₀⟩

end Anchor

end
end Voronoi.Hinge
