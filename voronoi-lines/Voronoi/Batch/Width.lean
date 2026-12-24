import Voronoi.Batch.Support

/-!
# Taking an arbitrarily small transverse width at the last step
-/

namespace Voronoi.Batch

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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

def Thin (f : Model S p) (K : ℝ) (i : Finset S.label) :=
  K*f.width i < f.a i*f.len i ∨ K*f.width i < f.sigma i*S.d i

theorem thin (mi : i ∈ S.M) (pk : 2 ≤ K) (l : ¬ Soft.Large S K i) :
    Thin f K i := by
  let T := S.within {i} (singleton_subset_iff.mpr mi)
  have old := f.data.hard.sub (singleton_subset_iff.mpr mi)
  have hard : Needle.Hard 101 K T := by
    refine ⟨old.1,fun j m => ⟨(old.2 j m).1,(old.2 j m).2.1,?_⟩⟩
    have e : j = i := mem_singleton.mp m
    rw [e]
    exact l
  have sm : p.c ≤ 1/2 := by linarith only [p.units.narrow]
  obtain ⟨x,y,b⟩ := Needle.chord hard (f.group.sub (singleton_subset_iff.mpr mi)) sm pk
    (show i ∈ T.M from mem_singleton_self _)
  have hit : S.Hit i x y := ⟨mi,b.hit.left,b.hit.right,b.hit.ne⟩
  have r : K*Powers.width S i x y < f.a i*ShortPairs.length S i x y ∨
      K*Powers.width S i x y < Chords.slope S x y*S.d i := b.width
  have h := f.chord mi
  rcases Powers.unique (f.roles.three mi) hit h.hit b.short h.short with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact r
  rw [Powers.width,max_comm,ShortPairs.length_comm,Chords.slope_symm] at r
  exact r

end
end Voronoi.Batch
