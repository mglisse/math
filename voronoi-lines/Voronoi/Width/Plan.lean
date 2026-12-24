import Voronoi.Width.Annuli
import Voronoi.Short.All

/-!
# Constant cost for Lipschitz widths and for either terminal order
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {U₀ : (ℕ → ℕ) → Prop}

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

theorem spaced_in (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {P Q : ℕ → Sample R3 χ → Prop} (next : Feasible a Q U₀)
    (plan : ∀ q S, P q S → ∃ (x : Finset S.label → E) (a s : Finset S.label → ℝ),
      Grouping.Spacing S.M x a s ∧
      ∀ (c : Finset S.label → ℕ) i, i ∈ S.M →
      ∀ g, Grouping.Class (S.piece c i).M x a g → Q q (S.piece c i)) : Feasible a P U₀ := by
  obtain ⟨D,pack⟩ := Spatial.packing E 4000
  refine next.fixed_partition (D*2+1) ?_
  intro q S h
  obtain ⟨x,a,s,v,t⟩ := plan q S h
  obtain ⟨g,c,l,z⟩ := v.group pack
  have sub : S.M.image c ⊆ range (D*2+1) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (l i hi)
  refine ⟨ℕ,c,?_,fun i hi => represents (t c i hi g (z.restrict i))⟩
  convert (card_le_card sub).trans_eq (card_range _) using 1
  congr 2
  exact Subsingleton.elim _ _

theorem spaced {P Q : ℕ → Sample R3 χ → Prop} (next : Feasible a Q U₀)
    (plan : ∀ q S, P q S → ∃ (x : Finset S.label → R3) (a s : Finset S.label → ℝ),
      Grouping.Spacing S.M x a s ∧
      ∀ (c : Finset S.label → ℕ) i, i ∈ S.M →
      ∀ g, Grouping.Class (S.piece c i).M x a g → Q q (S.piece c i)) : Feasible a P U₀ :=
  spaced_in R3 next plan

theorem bearing_stage [Geometry χ] [Costs U₀] (P : Angles χ) (z : U₀ P.labels) :
    Feasible (χ:=χ) 0 (fun q S => ∃ X g, Scene (P.atQ q) H S X g) U₀ := by
  let p := P.atQ 0
  have bound : 1 ≤ 2*radius p := by linarith only [big p]
  obtain ⟨R,n,l,w⟩ := Geometry.tall (χ:=χ) (2*radius p)
  let K := max 400 (max (32*p.K) (32*cut p*R+1))
  have small : 400 ≤ K := le_max_left _ _
  have large : 32*p.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have enough : 32*cut p*R < K :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  let b := 2*(p.b+n)+1
  have price := Costs.mul (Costs.constant (2^b)) (Costs.add z (Costs.constant l))
  refine (tall_heights bound U₀).spatial (K:=K) (by linarith only [small]) b price ?_
  rintro q S ⟨X,g,s⟩
  refine ⟨V S X g,?_,fun i hi => represents (s.leaf i hi)⟩
  intro i hi A
  exact s.tally hi A (n:=n) (R:=R) enough large small (P.bound q S)
    (fun d B => w d B q) (Nat.lt_succ_self _)

theorem slim_stage [Geometry χ] [Costs U₀] (P : Angles χ) (z : U₀ P.labels) (cap : 8*radius (P.atQ 0) ≤ H) :
    Feasible (χ:=χ) 0 (fun q S => normalized S ∧ ∃ X, Normals.Chart (P.atQ q) H S X ∧
      ∀ i ∈ S.M, ∀ j ∈ S.M, ‖X i-X j‖ < (P.atQ q).δ/8) U₀ := by
  refine spaced (bearing_stage P z (H:=H)) ?_
  rintro q S ⟨b,X,t,m⟩
  refine ⟨radial X (width S),width S,width S,radial_spacing t.unit (fun _ h => positive h),?_⟩
  intro c i _ g G
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨X,g,fun _ h => b _ (sub h),t.sub sub,fun _ h _ a => m _ (sub h) _ (sub a),G,cap⟩

end
end Voronoi.Width
