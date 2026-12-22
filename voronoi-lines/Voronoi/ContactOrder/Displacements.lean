import Voronoi.ContactOrder.Links

/-!
# A single bound in the horizontal and vertical coordinates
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
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem projected_move (p : Link P H f e) (k) :
    ‖P.X e k-P.Y e-‖P.V e k c‖ • g.T-(P.r1 e k-P.r0 e) • g.N‖ ≤
      800*η*‖P.V e k c‖ := by
  have eq : P.X e k-P.Y e-‖P.V e k c‖ • g.T-(P.r1 e k-P.r0 e) • g.N =
      ‖P.V e k c‖ • (P.ray e k c-g.T)+(P.r1 e k-P.r0 e) • (P.N e c-g.N) := by
    rw [P.travel e k c,smul_sub,smul_sub,← u.ray_eq p.mem k c]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_left (u.along _ p.mem k) (norm_nonneg (P.V e k c)),
    mul_le_mul_of_nonneg_left (u.linked_normal p c) (abs_nonneg (P.r1 e k-P.r0 e)),
    (u.perp _ p.mem k).2,mul_nonneg u.good.le (norm_nonneg (P.V e k c))]

theorem displacement (p : Link P H f e) (k) :
    ‖Height.h g.N (P.X e k-P.Y f)-‖P.V e k c‖ • g.T‖ ≤ 1000*η*‖P.V e k c‖ ∧
    |Height.z g.N (P.X e k-P.Y f)| * P.D f ≤ 1000*η*‖P.V e k c‖ := by
  have x := u.projected_move p k
  have m := (h_bound g.normN _).trans x
  have n := (z_bound g.normN _).trans x
  have zero : Height.z g.N g.T = 0 := g.NT
  have one : Height.z g.N g.N = 1 := by rw [alt,real_inner_self_eq_norm_sq,g.normN,one_pow]
  have proj : Height.h g.N g.T = g.T := by rw [horizontal,zero,zero_smul,sub_zero]
  have vert : Height.h g.N g.N = 0 := by rw [horizontal,one,one_smul,sub_self]
  rw [map_sub,map_sub,map_smul,map_smul,proj,vert,smul_zero,sub_zero] at m
  rw [map_sub,map_sub,map_smul,map_smul,zero,one,smul_zero,sub_zero,smul_eq_mul,mul_one] at n
  have b := u.toFar.tiny p.mem k c
  have l := u.linked p
  have pos := mul_nonneg u.good.le (norm_nonneg (P.V e k c))
  rw [← sub_add_sub_cancel (P.X e k) (P.Y e) (P.Y f),map_add,map_add,add_sub_right_comm]
  constructor
  · exact (norm_add_le _ _).trans (by linarith only [m,l.1,b,pos])
  have d := u.positive u.root
  have diff := (abs_sub_abs_le_abs_sub _ _).trans n
  have v := mul_le_mul_of_nonneg_right diff d.le
  have q := (mul_le_mul_of_nonneg_left p.longer (abs_nonneg (P.r1 e k-P.r0 e))).trans
    (u.perp _ p.mem k).2
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) d.le).trans
    (by linarith only [q,v,mul_le_mul_of_nonneg_right (u.cap f u.root) pos,l.2,b,pos])

theorem core_small : P.A.core ≤ η*P.D f := u.inside u.root

theorem size (p : Link P H f e) (k) : ‖P.V e k c‖ ≤ η*P.D f :=
  u.reach u.root p.mem k c

end Scene

end
end Voronoi.ContactOrder
