import Voronoi.Condense.Possible

/-!
# A point estimate for each long pair in a subfamily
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

theorem place {H : Finset ((S.label × S.label) × R3)} {A : Finset R3}
    (f : Model S p) (m : I ⊆ S.M) (z : Spots.Good S I A (1/2) H) (e : Bool) :
    ∃ k, Points f I k ∧ units I (f.R.long e) k ≤ 2*H.card := by
  have g (i) (mi : i ∈ I) : ∃ Z : R3,
      ((f.R.long e i,Z) ∈ H ∨ ((f.R.long e i).swap,Z) ∈ H) ∧
        dist Z (f.pos i) ≤ (3/2)*S.d i := by
    have d := f.roles.long (m mi) e
    obtain ⟨Z,_,v,x,h,b⟩ := z _ mi _ d.left _ d.right d.ne
    exact ⟨Z,v,by linarith only [b,Scene.any f (m mi) h,dist_triangle Z (S.Q i x) (f.pos i)]⟩
  choose! t a b using g
  obtain ⟨k,w,r⟩ := replace m b e
  exact ⟨k,w,r.trans (count a)⟩

theorem total (z : Listed s I zone K₀ n) : (support I).card ≤ K₀*3 := by
  apply (f.roles.support_le z.mem).trans
  letI : DecidableEq S.label := Classical.typeDecidableEq _
  have b : (I.image f.R.short).card ≤ K₀ := by
    by_cases v : zone = .low
    · exact (Batch.left ..).trans (z.known v)
    obtain ⟨q,_,h⟩ := z.file v
    exact (Batch.left ..).trans h
  exact (Nat.add_le_add (Nat.add_le_add b ((Batch.left ..).trans (z.long false)))
    ((Batch.left ..).trans (z.long true))).trans_eq (by ring)

end
end Voronoi.Condense
