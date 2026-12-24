import Voronoi.Mast.Group

/-!
# Grouping the intervals separately on each short pair
-/

namespace Voronoi.Mast

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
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
open Bend (Small reach)
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}

structure Names (f : Model S p) (I : Finset (Finset S.label)) (name : Finset S.label → ℕ) :
    Prop where
  sub : I ⊆ S.M
  small : ∀ i ∈ I, Small f i
  close : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f.R.short i = f.R.short j → name i = name j →
    span f i ≤ finish S j
  apart : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f.R.short i = f.R.short j → name i+2 ≤ name j →
    10^7*span f i < span f j

theorem Names.subset (y : Names f I name) (j : I₁ ⊆ I) : Names f I₁ name :=
  ⟨j.trans y.sub,fun _ m => y.small _ (j m),fun _ m _ n => y.close (j m) (j n),
    fun _ m _ n => y.apart (j m) (j n)⟩

theorem names {q : Finset S.label → s.Cell} (u : I ⊆ S.M) (x : ∀ i ∈ I, Small f i)
    (v : ∀ i ∈ I, s.fine i ≤ q i ∧ q i ≤ s.bottom i) :
    ∃ name, Names f I name ∧ units I f.R.short name ≤ units I f.R.short q := by
  let C := cl I f.R.short
  have step (e) : ∃ n ≤ ((C e).image q).card,
      ∃ k, Offsets.Groups (span f) (finish S) (C e) (10^7) n k := by
    have j : C e ⊆ I := Origins.cl_sub ..
    exact groups (s:=s) (j.trans u) (fun _ m => x _ (j m))
      (fun _ a _ b => (mem_cl.mp a).2.trans (mem_cl.mp b).2.symm)
      (fun _ m => v _ (j m))
  choose n h k d using step
  let g (i) := k (f.R.short i) i
  refine ⟨g,⟨u,x,?_,?_⟩,?_⟩
  · intro i mi j mj a l
    unfold g at l
    rw [←a] at l
    exact (d _).close _ (Tickets.self _ mi) _ (mem_cl.mpr ⟨mj,a.symm⟩) l
  · intro i mi j mj a l
    unfold g at l
    rw [←a] at l
    exact (d _).apart _ (Tickets.self _ mi) _ (mem_cl.mpr ⟨mj,a.symm⟩) l
  rw [Lanes.sum_units,Lanes.sum_units]
  refine sum_le_sum fun e _ => le_trans ?_ (h e)
  rw [←card_range (n e)]
  apply card_le_card
  intro l m
  obtain ⟨j,mj,rfl⟩ := mem_image.mp m
  unfold g
  rw [(mem_cl.mp mj).2]
  exact mem_range.mpr ((d e).bound _ mj)

theorem Names.near (y : Names f I name) (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (b : name i = name j) (e : Bool) :
    10*dist (point f e j) (point f e i) ≤ S.d i :=
  Mast.near (y.sub mi) (y.sub mj) a (y.close mi mi rfl rfl) (y.close mj mi a.symm b.symm) e

end
end Voronoi.Mast
