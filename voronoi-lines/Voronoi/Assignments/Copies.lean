import Voronoi.Assignments.Groups

/-!
# Counting a fixed assignment of copies
-/

namespace Voronoi.Assignments

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Copies Bundle Chords
variable {τ κ : ℝ} {β : Type}

theorem copies (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (len : Rate μ 0 x) (sf : Rate μ (Current.extra μ+1) f) :
    Guard.Bound (χ:=χ) (fun S => Assigned (x (levels S.n)) R f S) (Rate μ 2) := by
  obtain ⟨D,pack⟩ := Spatial.packing (R3 × ℝ) 4000
  refine (grouped (R:=R) pv pz len sf).partition (D*2+1) ?_
  intro S h
  obtain ⟨u,t⟩ := S.choose_role 0
  let x := fun i => S.Q i (u i)
  obtain ⟨g,c,l,z⟩ := (spacing (ordinary S) x).group pack
  have sub : S.M.image c ⊆ range (D*2+1) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (l i hi)
  refine ⟨ℕ,c,?_,?_⟩
  · convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have s : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨h.sub s,x,g,(ordinary S).sub s,z.restrict i,fun j m => ⟨_,(t j (s m)).1,rfl⟩⟩

end
end Voronoi.Assignments
