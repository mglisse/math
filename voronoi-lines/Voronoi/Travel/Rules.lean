import Voronoi.Travel.Caps

/-!
# Reduction of hereditary length conditions to thin marks in two caps
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

namespace Rules
variable {R₀ : Rule}

def Realized (R₀ : Rule) (S : Sample R3 χ) (a t : Finset S.label → ℝ) :=
  ∃ d w : Finset S.label → ℝ, (∀ i ∈ S.M, d i = S.d i ∧ w i = a i*S.d i ∧
    d i^2/w i = t i) ∧ R₀.ok d w S.M

theorem Realized.sub (v : Realized R₀ S a t) (b : I ⊆ S.M) :
    Realized R₀ (S.within I b) a t := by
  obtain ⟨d,w,e,h⟩ := v
  exact ⟨d,w,fun _ m => e _ (b m),R₀.sub h b⟩

structure Thin (R₀ : Rule) (S : Sample R3 χ) (c : ℝ) (a t : Finset S.label → ℝ) : Prop
    extends Measurements S a t where
  test : Realized R₀ S a t
  small : ∀ i ∈ S.M, 64*a i ≤ c

def Directed (R₀ : Rule) (c : ℝ) (S : Sample R3 χ) :=
  ∃ a t, Thin R₀ S c a t ∧ Aligned S c ∧ Near S a ∧ ∃ U, Cap S U

def Framed (R₀ : Rule) (c J : ℝ) (S : Sample R3 χ) :=
  ∃ a t, Group S c J a t ∧ Realized R₀ S a t ∧ ∃ U, Cap S U

theorem directed {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (p : Setup c ε η J) (h : Guard.Bound (χ:=χ) (Framed R₀ c J) Λ) :
    Guard.Bound (χ:=χ) (Directed R₀ c) Λ := by
  refine by_normals p h ?_ ?_
  · rintro S ⟨a,t,m,_⟩ i mi
    linarith only [m.toMeasurements.short mi,
      mul_le_mul_of_nonneg_right (m.small _ mi) (S.positive_r _ mi).le,
      mul_pos (m.pa _ mi) (S.positive_r _ mi)]
  rintro S ⟨a,t,m,d,v,U,close⟩ I sub cap bands
  exact ⟨a,t,⟨m.toMeasurements.sub sub,fun _ h => m.small _ (sub h),
    fun _ h _ x _ j => d _ (sub h) _ x _ (sub j),fun _ h => v _ (sub h),cap,bands⟩,
    m.test.sub sub,U,close.unit,fun _ m => close.near _ (sub m)⟩

theorem thin {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (cost : Guard.Bound (χ:=χ) (Directed R₀ c) Λ) (pc : 0 < c) (small : 1000*c ≤ 1) :
    Guard.Bound (χ:=χ) (fun S => ∃ a t, Thin R₀ S c a t) Λ := by
  refine by_direction cost pc (by linarith only [small]) ?_
  rintro S ⟨a,t,h⟩
  refine ⟨a,t,h.toMeasurements,h.small,?_⟩
  intro I sub N e near d v
  refine ⟨a,t,⟨(h.toMeasurements.sub sub).face N,h.test.sub sub,
    fun _ m => h.small _ (sub m)⟩,d,v,N,e,?_⟩
  intro i m x k
  let V := ((S.L x).face N).u
  change 3 ≤ 4*inner ℝ N V
  have z := real_inner_le_norm N (N-V)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,e,norm_sub_rev] at z
  have w : ‖V-N‖ ≤ c/2 := near i m x k
  linarith only [w,z,small]

theorem reduce_at (j₀ : ℕ) (R₀ : Rule) (cost : ∀ V : Motion χ, ∀ P : Angles χ,
    Agreement.Bound j₀ (V.price V.need) → Agreement.Bound j₀ P.labels → ∀ c ε η J, Setup c ε η J →
    100*c ≤ (P.atQ 0).δ → 128000000*c ≤ 1 → 1000000*Width.cut (P.atQ 0)*c ≤ 1 →
    Guard.Bound (χ:=χ) (Framed R₀ c J) (Agreement.Bound j₀)) :
    Guard.Bound (χ:=χ) R₀.applies (Agreement.Bound j₀) := by
  obtain ⟨V,pv⟩ := Interleave.motion χ j₀
  obtain ⟨P,pz⟩ := Interleave.angles χ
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
  have hi := all_breadths_at V P (pv _) (pz _) (show 0 < c/64 by positivity)
  have lo := thin (directed p (cost V P (pv _) (pz _) c ε η J p (by linarith only [pc,g]) e tiny)) pc p.tiny
  refine lo.split hi ?_
  rintro S ⟨d,h,q,w⟩
  obtain ⟨a,m,b⟩ := measurements q
  have r : Realized R₀ S a (fun i => d i^2/h i) :=
    ⟨d,h,fun _ mi => ⟨(q _ mi).1,(b _ mi).1.symm,rfl⟩,w⟩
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

theorem reduce (R₀ : Rule) (cost : ∀ _ : Motion χ, ∀ P : Angles χ, ∀ c ε η J, Setup c ε η J →
    100*c ≤ (P.atQ 0).δ → 128000000*c ≤ 1 → 1000000*Width.cut (P.atQ 0)*c ≤ 1 →
    Guard.Bound (χ:=χ) (Framed R₀ c J)) : Guard.Bound (χ:=χ) R₀.applies := by
  apply Guard.Bound.classical_rate
  refine reduce_at 1 _ ?_
  intro V P _ _ c ε η J p e l tiny
  obtain ⟨f,s,y⟩ := cost V P c ε η J p e l tiny
  exact ⟨f,s.iterated,y⟩

end Rules

end
end Voronoi.Travel
