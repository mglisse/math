import Voronoi.Climb.Depart

/-!
# Uniform price for the initial paths
-/

namespace Voronoi.Climb

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}

structure Initial (s : Scene f) (w w' : s.Cell → ℕ) (h F N : ℕ) : Prop where
  wide : ∀ b, Double.Start S.M s.first s.bottom (f.R.pair b) w w' h F N
  fine : Double.Start S.M s.fine s.bottom f.R.short w w' h F N

def Offer (p : Plot.Parameters χ) (F h N : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f) {w w' : s.Cell → ℕ},
    levels S.n = h → Branches.Walks w w' → Initial s w w' h F N

theorem early_at (V : Motion χ) (pv : ∀ b, Agreement.Bound depth₀ (V.price b))
    {g : ℕ → ℕ} (a : Agreement.Bound depth₀ g) :
    Agreement.Bound depth₀ (Early.cost V g) :=
  (OneBand.density (pv _)).add (a.mul (.const _))

theorem offer (p : Plot.Parameters χ) (V : Motion χ) (F : ℕ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (Offer p F) (Agreement.Bound depth₀) := by
  obtain ⟨v,w₀⟩ := setup_at p V pz
  have a := Once.ticket v.shortRows F (u:=v.price)
    ((Agreement.Bound.const 2).mul (early_at V pv (Powers.expense_at V pv v.steps _ w₀)))
  have b := Once.ticket v.longRows F (u:=v.other)
    ((Agreement.Bound.const 2).mul (early_at V pv (Powers.expense_at V pv v.steps _ w₀)))
  refine ⟨_,a.add b,?_⟩
  rintro h N low₀ S f s w w' rfl ord
  have a₀ := (Nat.le_add_right ..).trans low₀
  have b₀ := (Nat.le_add_left ..).trans low₀
  constructor
  · intro l
    cases l with
    | none =>
      have t (i) (m : i ∈ S.M) : s.first i ≤ s.middle i := (s.chain m).2.2.2.1
      exact Double.start (v.short_part (high s) ord.left t) (v.short_part (high s) ord.right t) a₀
    | some e =>
      exact Double.start (v.long_part (s:=s) ord.left e)
        (v.long_part (s:=s) ord.right e) b₀
  exact Double.start (v.short_part (low s) ord.left (fun _ _ => le_rfl))
    (v.short_part (low s) ord.right (fun _ _ => le_rfl)) a₀

theorem Initial.launch (a : Initial s w w' (levels S.n) F n)
    (b : ∃ k D, Depot.Allowed (levels S.n) n k D ∧
      ∀ e, Depot.Repeated S.M s.coarse s.leaf (f.R.long e) w k D) :
    Double.Launch S.M f.R s.coarse s.fine s.bottom s.leaf s.first w w' (levels S.n) F n :=
  ⟨Needle.size S,fun _ m => (s.chain m).2.2.2.2.1,
    fun _ m => (s.chain m).2.2.2.1.trans ((high s).low _ m),
    fun _ m => (s.chain m).1,(low s).low,a.wide,a.fine,b⟩

end
end Voronoi.Climb
