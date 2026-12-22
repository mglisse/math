import Voronoi.ContactOrder.Plane
import Voronoi.Log.ChartPanel
import Voronoi.Exposure.Slopes

/-!
# The later witnesses reach a common family of chart annuli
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
variable {B : Scale R3} {X Y N T : R3}

def roles (H : Finset (Edge S)) :=
  ∀ a, ∀ e ∈ H, ∀ w ∈ H, S.color (site e a) = S.color (site w a)

theorem roles.sub (p : roles H) (g : F ⊆ H) : roles F :=
  fun a _ h _ m => p a _ (g h) _ (g m)

theorem by_roles (H : Finset (Edge S))
    (pay : ∀ F ⊆ H, F.Nonempty → roles F → Cheap F C) : Cheap H (C*(2*16)) := by
  let c := fun z : Edge S => (S.color z.1.1,S.color z.2.1)
  apply finite_code c
  · rw [Fintype.card_prod,Fintype.card_fin]
    have m : S.k+2 ≤ 4 := Nat.add_le_add_right S.small 2
    exact Nat.mul_le_mul m m
  intro F s n t
  refine pay F s n ?_
  intro a e h w g
  cases a
  · exact congrArg Prod.fst (t _ h _ g)
  · exact congrArg Prod.snd (t _ h _ g)

theorem projected_roles (p : roles H) (v : P.Valid H L) (m : e ∈ H) :
    RoleGraph S (projectedPairs H) (S.color e.1.1) (S.color e.2.1) := by
  refine ⟨((v.core _ m).direct false).ne_color,?_⟩
  intro x y g
  obtain ⟨w,n,rfl,rfl⟩ := projected_mem g
  exact ⟨p false _ n _ m,p true _ n _ m⟩

theorem projected_hit {e : Edge S} (p : visits e i) (l : e.1.1 = x) (r : e.2.1 = y) :
    S.Hit i x y := by subst x y; exact p

namespace Patch
open Local
variable (u : Patch P H L η B δ)
include u

theorem along (m : e ∈ H) (n : w ∈ H) (k) (c : ‖dir P B w k-T‖ ≤ 601*δ) :
    Along (S.Y B (P.base e)) T (S.Y B (P.next w k)) ‖delta P B w k‖ (1000*δ) := by
  have t : Along (S.Y B (P.base e)) (dir P B w k) (S.Y B (P.next w k)) ‖delta P B w k‖ δ := by
    unfold Local.Along dir
    rw [← Frame.dir_eq (u.nonzero n k),delta,sub_sub_sub_cancel_left]
    exact (u.centers _ m _ n).trans (u.relative n k)
  exact t.adjust (u.nonzero n k) c (by linarith only [u.posδ])

theorem trail (m : e ∈ H) (unit : ‖T‖ = 1)
    (c : ∀ w ∈ H, ∀ k, ‖dir P B w k-T‖ ≤ 601*δ)
    (G : TestGraph S q) (graph : ∀ f, projectedPairs H (G.x f) (G.y f)) :
    Exposure.Trail G B (S.Y B (P.base e)) T (1000*δ) (rings P B u.posK) := by
  refine ⟨unit,u.fine m,?_⟩
  intro k f
  obtain ⟨w,n,l,r⟩ := projected_mem (graph f)
  exact ⟨_,projected_hit (u.outer _ n k) l r,_,u.length_bounds n k,u.along m n k (c _ n k)⟩

theorem anchors {ι : Type} (m : e ∈ H) (a) {l : ι ↪ S.label}
    (appears : ∀ i, ∃ w ∈ H, l i = site w a) :
    Exposure.Side S B (S.Y B (P.base e)) l (S.grad B (P.base e) (site e a))
      (S.res B (P.base e) (site e a)) (Frame.direction (axis P B e)) 10000 (1000*δ) := by
  refine ⟨le_trans (by norm_num : (1:ℝ)/10000 ≤ 1) (u.residuals m a).1,
    u.angle_at m a,?_,?_,?_⟩
  · intro i
    obtain ⟨w,n,r⟩ := appears i
    rw [r]
    exact (u.direction n a).trans (by norm_num)
  · intro i
    obtain ⟨w,n,r⟩ := appears i
    rw [r]
    exact u.at_center m n a
  · intro i
    obtain ⟨w,n,r⟩ := appears i
    rw [r]
    exact u.reference m n a

end Patch

end
end Voronoi.ContactOrder
