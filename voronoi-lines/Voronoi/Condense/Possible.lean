import Voronoi.Condense.Select
import Voronoi.Spots.Obtain

/-!
# Moving every listed point to a contact at minimum diameter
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

theorem replace (m : I ⊆ S.M) (l : ∀ i ∈ I, dist (t₁' i) (f.pos i) ≤ (3/2)*S.d i) (e : Bool) :
    ∃ k, Points f I k ∧ units I (f.R.long e) k ≤ units I (f.R.long e) t₁' := by
  let T (Z : R3) := I.filter fun i => t₁' i = Z
  have v (Z : R3) (a : (T Z).Nonempty) :
      ∃ k ∈ T Z, ∀ j ∈ T Z, S.d k ≤ S.d j := exists_min_image _ S.d a
  choose! u mem fit using v
  have n (i) (mi : i ∈ I) : i ∈ T (t₁' i) := mem_filter.mpr ⟨mi,rfl⟩
  have a (i) (mi : i ∈ I) := mem_filter.mp (mem _ ⟨i,n i mi⟩)
  refine ⟨u ∘ t₁',⟨m,fun i mi => m (a i mi).1,?_⟩,post I (f.R.long e) t₁' u⟩
  intro i mi
  have z := l _ (a i mi).1
  rw [(a i mi).2] at z
  dsimp only [Function.comp_apply]
  linarith only [z,l i mi,fit _ ⟨i,n i mi⟩ i (n i mi),
    dist_triangle_left (f.pos (u (t₁' i))) (f.pos i) (t₁' i)]

theorem count {H : Finset ((S.label × S.label) × R3)} {r : Finset S.label → S.label × S.label}
    (b : ∀ i ∈ I, (r i,t₁' i) ∈ H ∨ ((r i).swap,t₁' i) ∈ H) :
    units I r t₁' ≤ 2*H.card := by
  letI : DecidableEq S.label := Classical.typeDecidableEq _
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  let g (v : (S.label × S.label) × R3) := (v.1.swap,v.2)
  unfold units
  have sub : I.image (fun i => (r i,t₁' i)) ⊆ H ∪ H.image g := by
    refine image_subset_iff.mpr fun i m => mem_union.mpr ((b i m).imp_right fun l => ?_)
    exact mem_image.mpr ⟨_,l,by simp [g]⟩
  exact (card_le_card sub).trans ((card_union_le ..).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm))

end
end Voronoi.Condense
