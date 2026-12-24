import Voronoi.Plot.Reference

/-!
# Choosing signs once for the two short roles
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r s c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}

structure Signed (f : Model S p) where
  frame : Frame R3
  caps : Stations.Caps S frame
  sense : Bool → Bool
  sign : ∀ i ∈ S.M, ∀ e, Midpoints.Sign S f.a frame i (f.R.atEnd e i) (sense e)
  first : Bool
  order : ∀ i ∈ S.M, f.R.atEnd first i < f.R.atEnd (!first) i

theorem keep_sign {s : Bool} (h : Midpoints.Sign S a b i x s) (j : I ⊆ S.M) :
    Midpoints.Sign (S.within I j) a b i x s := by
  obtain ⟨W,d,t⟩ := h
  exact ⟨W,⟨d.obs,d.wide,d.arm⟩,t⟩

def Signed.sub (h : Signed f) (j : I ⊆ S.M) : Signed (f.sub j) :=
  ⟨h.frame,⟨fun _ m => h.caps.direction _ (j m),fun _ m => h.caps.near _ (j m)⟩,
   h.sense,fun _ m e => keep_sign (h.sign _ (j m) e) j,h.first,fun _ m => h.order _ (j m)⟩

abbrev Choice := Bool × (Bool → Bool)

theorem signs (f : Model S p) :
    Sight.Select S.M (Fintype.card Choice)
      (fun I => ∃ j : I ⊆ S.M, Nonempty (Signed (f.sub j))) := by
  obtain ⟨b,v⟩ := Stations.caps f.group.dir f.group.cap p.units.narrow
  have sm : 1000*p.c ≤ 1 := by linarith only [p.units.narrow]
  choose! s a using fun i (m : i ∈ S.M) (e : Bool) => Midpoints.choose_sign f.group sm b m (f.roles.both m e).left
  let c (i) : Choice := (decide (f.R.y i < f.R.x i),s i)
  apply Sight.select (card_le_univ (S.M.image c))
  rintro I j ⟨u,n⟩ same
  refine ⟨j,⟨b,⟨fun _ m => v.direction _ (j m),fun _ m => v.near _ (j m)⟩,
    (c u).2,?_,(c u).1,?_⟩⟩
  · intro i m e
    rw [same _ n _ m]
    exact keep_sign (a i (j m) e) j
  intro i m
  rw [same _ n _ m]
  change f.R.atEnd (decide (f.R.y i < f.R.x i)) i <
    f.R.atEnd (!(decide (f.R.y i < f.R.x i))) i
  rcases lt_or_gt_of_ne (f.chord (j m)).hit.ne with l|l
  · simpa only [Trio.atEnd,decide_eq_false l.not_gt,Bool.not_false,if_true,
      Bool.false_eq_true,if_false] using l
  simpa only [Trio.atEnd,decide_eq_true l,Bool.not_true,if_true,
    Bool.false_eq_true,if_false] using l

end
end Voronoi.Plot
