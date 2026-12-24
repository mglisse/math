import Voronoi.Hinge.Group

/-!
# A scalar annulus controls the true turn at both short roles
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

structure Anchor (f : Model S p) (zone : Zone) (b : Frame R3)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (r₀ : Fin h → ι × ι → I) (u : Fin h)
    (t : Fin m → Fin h) (d' : Annuli m space) (y₁ : ℝ)
    (a₀ : ι × ι) (c : Frame R3) : Prop
    extends Band f zone b E₀ L₁ r₀ u t d' y₁ where
  mem : a₀ ∈ E₀
  focus : Tripod.Focus f c (r₀ u a₀).val
  near : ∀ w ∈ E₀, Kite.angle f false c (r₀ u w).val ≤ 32*d'.core

namespace Anchor
variable (q₀ : Anchor f zone b E₀ L₁ r₀ u t d' y₁ a₀ c)
variable (d : Clock s I zone b ε K₀ n)
include q₀ d

theorem low (i : Fin m) (q : c₀ ∈ E₀) (e : Bool) :
    Pointer.width f zone (r₀ (t i) c₀).val ≤ Kite.angle f e c (r₀ (t i) c₀).val ∧
    d'.lo i ≤ 3*Kite.angle f e c (r₀ (t i) c₀).val := by
  obtain ⟨l,r⟩ := (q₀.apart (q₀.diff i) q q₀.mem).lower d
    (r₀ (t i) c₀).property (r₀ u a₀).property q₀.focus e
  have x := dist_triangle (time f b (r₀ (t i) c₀).val) (time f b (r₀ u a₀).val) y₁
  exact ⟨l,by linarith only [x,r,q₀.core _ q₀.mem,(q₀.range i _ q).1,wide d' i,d'.core_pos]⟩

theorem upper (i : Fin m) (q : c₀ ∈ E₀) (e : Bool) :
    Kite.angle f e c (r₀ (t i) c₀).val ≤ 60*d'.hi i := by
  let X := (r₀ (t i) c₀).val
  let Y := (r₀ u c₀).val
  have v := q₀.apart (q₀.diff i) q q
  have h := v.near d (r₀ (t i) c₀).property (r₀ u c₀).property (q₀.left _ _ q) (q₀.left _ _ q)
  have w : Pointer.width f zone X + Pointer.width f zone Y ≤ dist (time f b X) (time f b Y) :=
    v.widths d (r₀ (t i) c₀).property (r₀ u c₀).property false false
  have a : Kite.angle f e c X ≤ Pointer.width f zone X + Kite.angle f false c X := by
    unfold Kite.angle
    rw [←dist_eq_norm,←dist_eq_norm]
    exact (dist_triangle _ (pole f false X) _).trans (add_le_add_left
      (Tripod.normal_width f (d.mem (r₀ (t i) c₀).property)
        (f.roles.long (d.mem (r₀ (t i) c₀).property) e).left zone) _)
  have b₀ : dist (time f b X) (time f b Y) ≤ d'.hi i + d'.core :=
    (dist_triangle_right _ _ y₁).trans (add_le_add (q₀.range i _ q).2 (q₀.core _ q))
  linarith only [w,h,b₀,a,q₀.near _ q,Tripod.triangle' f false c X Y,
    width_pos f (d.mem (r₀ u c₀).property) zone,d'.core_pos,d'.valid i,wide d' i]

end Anchor

end
end Voronoi.Hinge
