import Voronoi.ContactOrder.Neighbors

/-!
# Representatives for the second finite test
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}
open NearFoot
variable {τ : ℝ}

/-- The up to six edges, together with a choice of one edge for each
pair of original lines. All the left contacts are small. -/
structure Street (P : ListData S b K) (H F : Finset (Edge S)) (L : ℕ) (η : ℝ)
    (c : Bool) (f : Edge S) (o : Bool) (g : Frame R3)
    (G : TestGraph S 0) (ξ ω τ ρ ζ : ℝ) extends Retag F f o G where
  scene : Scene P H L η c f o g
  acc : Accuracy ξ ω τ ρ ζ
  small : 10000*η ≤ ρ
  cap : η ≤ ζ
  links : ∀ e ∈ F, Link P H f e
  cluster : ∀ e ∈ F, AtZero P g.N (P.Q f o) e o (ρ/2*P.D f)

def rootNode (S : Sample R3) (N : R3) (A : Annuli b K) : Node S N :=
  ⟨0,map_zero _,A.core,A.core_pos⟩

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem origin : P.Y f-P.Q f o = P.r0 f • g.N := by
  rw [u.center u.root o,add_sub_cancel_left,u.axis]

theorem root_height : Height.z g.N (P.Y f-P.Q f o) = P.r0 f := by
  rw [u.origin,map_smul,alt,real_inner_self_eq_norm_sq,g.normN,one_pow,smul_eq_mul,mul_one]

theorem root_plane : Height.h g.N (P.Y f-P.Q f o) = 0 := by
  rw [horizontal,u.root_height,u.origin,sub_self]

theorem move_origin (X : R3) :
    Height.h g.N (X-P.Q f o) = Height.h g.N (X-P.Y f) ∧
    Height.z g.N (X-P.Q f o)-P.r0 f = Height.z g.N (X-P.Y f) := by
  have eq := sub_sub_sub_cancel_right X (P.Y f) (P.Q f o)
  rw [← eq,map_sub (Height.h g.N) (X-P.Q f o),map_sub (Height.z g.N) (X-P.Q f o),
    u.root_plane,u.root_height,sub_zero]
  exact ⟨rfl,rfl⟩

end Scene

namespace Street
variable (v : Street P H F L η c f o g G ξ ω τ ρ ζ)

abbrev member (j : G.J) : G.edge := (G.usedR j).choose
abbrev anchor (j : G.J) := v.src (member j)

include v in
theorem pd : 0 < P.D f := v.scene.positive v.scene.root

include v
theorem seen (i) : v.src i ∈ H := (v.links _ (v.mem i)).mem

theorem far (i) : P.D f ≤ P.D (v.src i) := (v.links _ (v.mem i)).longer

theorem near (i) : AtZero P g.N (P.Q f o) (v.src i) o (P.D (v.src i)/100) := by
  refine (v.cluster _ (v.mem i)).weaken ?_
  linarith only [mul_le_mul_of_nonneg_right v.acc.small (v.scene.positive v.scene.root).le,
    v.far i,v.scene.positive v.scene.root]

theorem partner (j : G.J) :
    Partner g.N g.e (P.Q (v.anchor j) (!o)-P.Q f o) (P.D (v.anchor j)) := by
  simpa only [axisFrom,if_true] using v.scene.partner (v.seen (member j)) (v.near (member j))

theorem second (j : G.J) : site (v.anchor j) (!o) = G.j j :=
  (v.right (member j)).trans (congrArg G.j (G.usedR j).choose_spec)

end Street

end
end Voronoi.ContactOrder
