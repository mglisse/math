import Voronoi.Local.Spacing

/-!
# Passing the contact condition through the cap partitions
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

open Travel

structure Thin (K : ℝ) (S : Sample R3) (c : ℝ) (a t : Finset S.label → ℝ) : Prop
    extends Measurements S a t where
  test : Law K S t
  small : ∀ i ∈ S.M, 64*a i ≤ c

def Directed (K : ℝ) (c : ℝ) (S : Sample R3) :=
  ∃ a t, Thin K S c a t ∧ Aligned S c ∧ Near S a ∧ ∃ U, Cap S U

def Framed (K : ℝ) (c J : ℝ) (S : Sample R3) :=
  ∃ a t, Group S c J a t ∧ Law K S t ∧ ∃ U, Cap S U

theorem directed (p : Setup c ε η J) (h : Guard.Bound (χ:=none) (Framed K c J)) :
    Guard.Bound (χ:=none) (Directed K c) := by
  refine by_normals p h ?_ ?_
  · rintro S ⟨a,t,m,_⟩ i mi
    linarith only [m.toMeasurements.short mi,
      mul_le_mul_of_nonneg_right (m.small _ mi) (S.positive_r _ mi).le,
      mul_pos (m.pa _ mi) (S.positive_r _ mi)]
  rintro S ⟨a,t,m,d,v,U,close⟩ I sub cap bands
  exact ⟨a,t,⟨m.toMeasurements.sub sub,fun _ h => m.small _ (sub h),
    fun _ h _ x _ j => d _ (sub h) _ x _ (sub j),fun _ h => v _ (sub h),cap,bands⟩,
    m.test.sub sub,U,close.unit,fun _ m => close.near _ (sub m)⟩

theorem thin (cost : Guard.Bound (χ:=none) (Directed K c)) (pc : 0 < c) (small : 1000*c ≤ 1) :
    Guard.Bound (χ:=none) (fun S => ∃ a t, Thin K S c a t) := by
  refine by_direction cost pc (by linarith only [small]) ?_
  rintro S ⟨a,t,h⟩
  refine ⟨a,t,h.toMeasurements,h.small,?_⟩
  intro I sub N e near d v
  refine ⟨a,t,⟨(h.toMeasurements.sub sub).face N,(h.test.sub sub).face N,
    fun _ m => h.small _ (sub m)⟩,d,v,N,e,?_⟩
  intro i m x k
  let V := ((S.L x).face N).u
  change 3 ≤ 4*inner ℝ N V
  have z := real_inner_le_norm N (N-V)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,e,norm_sub_rev] at z
  have w : ‖V-N‖ ≤ c/2 := near i m x k
  linarith only [w,z,small]



theorem framed (V : Motion) (P : Angles) (p : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ 1) (tiny : Falling.threshold P*c ≤ 1)
    (pk : 2 ≤ K) : Guard.Bound (χ:=none) (Framed K c J) := by
  obtain ⟨k,cost₀⟩ := plenty p.ph (Falling.amount P (max (8*K) (K*(2*Falling.threshold P))) (Stations.factor J))
  refine (banded V P p low l tiny K).layers (shades_small k) ?_
  rintro S ⟨a,t,q,w,U,cap⟩
  let m := Nat.log 2 (levels S.n)+k+1
  let z := fun i => Dyadic.color m (S.d i)
  refine ⟨Fin (m+1),z,(card_le_univ _).trans (by simp [m,shades]),?_⟩
  intro x _
  let Y := S.piece z x
  have b : Y.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have pn := levels_pos S.n
  refine ⟨a,t,q.sub b,⟨U,cap.unit,fun _ m => cap.near _ (b m)⟩,w.sub b,pk,?_⟩
  intro i mi j mj u
  exact Falling.split_for p pn (cost₀ _ pn) (S.positive_d _ (b mi)) (S.positive_d _ (b mj))
    (show z i = z j from (mem_fiber.mp mi).2.trans (mem_fiber.mp mj).2.symm) u

def Applies (K : ℝ) (S : Sample R3) := ∃ d h : Finset S.label → ℝ,
  (∀ i ∈ S.M, d i = S.d i ∧ Paths.Width S.L i (S.X i) (h i)) ∧
  Free K S.Q d (fun i => d i^2/h i) S.M

theorem bound (pk : 2 ≤ K) : Guard.Bound (χ:=none) (Applies K) := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  let L := 1000000*Width.cut (P.atQ 0)
  have pl : 0 < L := by unfold L; linarith only [Width.pos_cut (P.atQ 0)]
  let c := min (min 1 (P.atQ 0).δ / 128000000) (1/L)
  have v := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨e,g⟩ := le_min_iff.mp
    (show 128000000*c ≤ min 1 (P.atQ 0).δ by
      linarith only [show c ≤ min 1 (P.atQ 0).δ / 128000000 from min_le_left ..])
  have tiny : L*c ≤ 1 := (le_div_iff₀' pl).mp (min_le_right ..)
  obtain ⟨ε,η,J,p⟩ := Setup.make pc (by linarith only [pc,e])
  have hi := all_breadths V P (show 0 < c/64 by positivity)
  have lo := thin (directed p (framed V P p (by linarith only [pc,g]) e tiny pk)) pc p.tiny
  refine lo.split hi ?_
  rintro S ⟨d,h,q,w⟩
  obtain ⟨a,m,_⟩ := measurements q
  have r : Law K S (fun i => d i^2/h i) := by
    intro i mi j mj l ml f
    apply w _ mi _ mj _ ml
    refine ⟨?_,?_,?_,f.right,?_,?_,?_⟩
    · rw [(q i mi).1,(q j mj).1]
      exact f.left
    · rw [(q j mj).1,(q l ml).1]
      exact f.later
    · change K*(d j^2/h j) < d l
      rw [(q l ml).1]
      exact f.middle
    · unfold Close
      rw [(q j mj).1]
      exact f.ij
    · unfold Close
      rw [(q l ml).1]
      exact f.jk
    · unfold Close
      rw [(q l ml).1]
      exact f.ik
  let k := fun i => decide (64*a i ≤ c)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · left
    exact ⟨a,_,m.sub sub,r.sub sub,fun _ h =>
      of_decide_eq_true ((mem_fiber.mp h).2.trans z)⟩
  right
  intro j u
  have m₀ : ¬64*a j ≤ c := fun x => z ((mem_fiber.mp u).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub u)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub u)).le

end
end Voronoi.Local
