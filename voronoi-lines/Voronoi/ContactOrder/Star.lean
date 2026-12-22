import Voronoi.ContactOrder.Extremes

/-!
# Three spokes and their extensions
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

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem spoke (q : Accuracy ξ ω τ ρ ζ) (s : 10000*η ≤ ρ)
    (m : e ∈ H) (p : side (!o) f = side (!o) e) (l : P.D f ≤ P.D e)
    (x : P.D e ≤ (1+ρ/100)*P.D f) (h : w ∈ H) (a : side o e = side o w)
    (y : P.D e ≤ P.D w) :
    Link P H f w ∧ AtZero P g.N (P.Q f o) w o (ρ/2*P.D f) := by
  have d := u.positive u.root
  have b := mul_le_mul_of_nonneg_right q.small d.le
  exact ⟨⟨h,l.trans y,e,m,l,by linarith only [x,b,d],⟨_,p⟩,⟨_,a⟩⟩,
    ((u.near_origin m p l x).shift u.toValid m h a).weaken
      (by linarith only [u.core_small,mul_le_mul_of_nonneg_right s d.le,P.A.core_pos])⟩

theorem star (q : Accuracy ξ ω τ ρ ζ) (s : 10000*η ≤ ρ) (r : η ≤ ζ)
    (cuts : Local.AnnularCuts R3 0 n) (many : Tall.count 0 n+1+Exposure.loss d₀ (Exposure.cap 0) ≤ b)
    (gap : 16 ≤ ω*(K/4)) (wide : 80000 ≤ ξ^2*(K/4))
    (V : Finset (Edge S)) (sub : V ⊆ H) (size : V.card ≤ 3) (mem : f ∈ V)
    (same : ∀ e ∈ V, side (!o) f = side (!o) e)
    (low : ∀ e ∈ V, P.D f ≤ P.D e)
    (high : ∀ e ∈ V, P.D e ≤ (1+ρ/100)*P.D f)
    (big : ∀ e ∈ V, grows P H 1000000000 o e) :
    (V.image fun e => site e o).card ≤ 2 := by
  letI : Nonempty (Edge S) := ⟨f⟩
  unfold grows at big
  choose! next hit adj scale using big
  let B := V ∪ V.image next
  have cap : B.card ≤ 6 := (card_union_le ..).trans
    ((Nat.add_le_add_left card_image_le V.card).trans (by omega))
  have small (w) (i : w ∈ B) :
      Link P H f w ∧ AtZero P g.N (P.Q f o) w o (ρ/2*P.D f) := by
    rcases mem_union.mp i with z|z
    · exact u.spoke q s (sub z) (same _ z) (low _ z) (high _ z) (sub z) rfl le_rfl
    obtain ⟨e,m,rfl⟩ := mem_image.mp z
    exact u.spoke q s (sub m) (same _ m) (low _ m) (high _ m) (hit e m) (adj e m)
      (by linarith only [scale e m,u.positive (sub m)])
  obtain ⟨G,⟨t⟩⟩ := retag (show f ∈ B from mem_union_left _ mem)
    (fun e h => (small e h).1.mem) cap u.toValid u.colors o
  let v : Street P H B L η c f o g G ξ ω τ ρ ζ :=
    ⟨t,u,q,s,r,fun _ h => (small _ h).1,fun _ h => (small _ h).2⟩
  apply v.extreme cuts many gap wide (site f (!o))
  intro x h
  obtain ⟨e,m,rfl⟩ := mem_image.mp h
  exact ⟨e,mem_union_left _ m,rfl,congrArg Prod.fst (same _ m).symm,next e,
    mem_union_right _ (mem_image_of_mem next m),congrArg Prod.fst (adj e m).symm,scale e m⟩

end Scene

end
end Voronoi.ContactOrder
