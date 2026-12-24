import Voronoi.Aperture.Contact

/-!
# Working at the normal of either contact
-/

namespace Voronoi.Aperture

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ T K R ρ κ η J : ℝ}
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
open Ledge Endpoint Departure Pitch Timeline
variable {ι : Type} {M : ℕ} {E V : Finset (ι × ι)} {L : ι → S.label}
variable {r : Fin h → ι × ι → I} {u v w : Fin h} {l a : Fin h → ℝ}
variable {z : Setup f} {A B C D : ι × ι} {G : Fin h → S.label → ℝ}
variable {strong : Bool}

namespace Screen
variable (t : Screen z E L r M b l a e strong)
include t

theorem aim (p : A ∈ E) (i : Fin h) (d : Bool) :
    Arena.Aim b (l i) (a i) (pole f d (r i A).val) (ang f z.c (r i A).val) := by
  apply t.ready.aim i A p
  have x := (t.entry i p).good
  change dist (pole f d (r i A).val) (pole f false (r i A).val) ≤
    ang f z.c (r i A).val/200
  rw [dist_eq_norm]
  linarith only [Pitch.swap f x.mem d,x.low,x.pos]

theorem cone (p : A ∈ E) (i : Fin h) (d : Bool) :
    Bearing.Cone b (l i) (a i) (pole f d (r i A).val) (ang f z.c (r i A).val) :=
  Bearing.cone (t.aim p i d)

theorem orth (p : A ∈ E) (i : Fin h) (d : Bool) :
    inner ℝ (pole f d (r i A).val) (S.L (label L d A)).u = 0 := by
  rw [t.pole_eq p,real_inner_comm]
  exact normal_orth ..

theorem positive (p : A ∈ E) (i : Fin h) (d : Bool) :
    0 < z.sense d * inner ℝ (pole f d (r i A).val) (S.L (label L (!d) A)).u := by
  rw [←t.read p]
  linarith only [(t.entry i p).reads d,ap f (t.mem p i)]

theorem before (p : A ∈ E) (i : Fin h) (d : Bool)
    (y : Arena.Advice S b l a (Arena.origins S) G)
    (g : Rim.view b (l i) (a i) S (label L d A) (label L (!d) A)) :
    Arena.signed (z.sense d) G i (label L d A) <
      Arena.signed (z.sense d) G i (label L (!d) A) :=
  Bearing.before y (t.sign d) g (t.framed p i d) (t.framed p i (!d))
    (t.cone p i d) (t.orth p i d) (t.positive p i d)

end Screen

end
end Voronoi.Aperture
