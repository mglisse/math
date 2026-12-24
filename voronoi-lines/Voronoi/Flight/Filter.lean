import Voronoi.Flight.Advance
import Voronoi.Precision.Geometry

/-!
# Passing arbitrary hereditary geometric conditions to thin marks in two caps
-/

namespace Voronoi.Flight

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Travel
variable {H₀ ℓ α β γ : ℝ}

/-- The extra conditions on a family survive restriction and a new choice of signs for
the input directions. -/
structure Stable (Q : Sample R3 χ → Prop) : Prop where
  sub : ∀ {S}, Q S → ∀ {I} (b : I ⊆ S.M), Q (S.within I b)
  face : ∀ {S}, Q S → ∀ N, Q (Bundle.orient S N)

def Framed (Q : Sample R3 χ → Prop) (c J : ℝ) (S : Sample R3 χ) :=
  Q S ∧ ∃ a t U, Paths.Group S c J a t ∧ Cap S U

def Facing (Q : Sample R3 χ → Prop) (c : ℝ) (S : Sample R3 χ) :=
  Q S ∧ ∃ a t U, Paths.Measurements S a t ∧ (∀ i ∈ S.M, 64*a i ≤ c) ∧
    Aligned S c ∧ Paths.Near S a ∧ Cap S U

def Narrow (Q : Sample R3 χ → Prop) (c : ℝ) (S : Sample R3 χ) :=
  Q S ∧ ∃ a t, Paths.Measurements S a t ∧ ∀ i ∈ S.M, 64*a i ≤ c

variable {Q₀ : Sample R3 χ → Prop}
/-- The two cap partitions have a cost independent of the additional
geometric condition and of the bound used on the final sample. -/
theorem facing_cost (p : Setup c ε η J) :
    ∃ B : ℕ, ∀ {Q : Sample R3 χ → Prop} {f}, Stable Q →
      Guard.Pays (Framed Q c J) f → Guard.Pays (Facing Q c) (fun l => B*f l) := by
  obtain ⟨B,r⟩ := normal_cost (χ:=χ) p
  refine ⟨B,?_⟩
  intro Q h₀ h v
  refine r v ?_ ?_
  · rintro S ⟨_,a,t,U,m,z,_⟩ i mi
    linarith only [m.short mi,mul_le_mul_of_nonneg_right (z _ mi) (S.positive_r _ mi).le,
      mul_pos (m.pa _ mi) (S.positive_r _ mi)]
  rintro S ⟨w,a,t,U,m,z,d,u,b⟩ I sub cap bands
  exact ⟨h.sub w sub,a,t,U,⟨m.sub sub,fun _ l => z _ (sub l),
    fun _ e _ x _ j => d _ (sub e) _ x _ (sub j),fun _ e => u _ (sub e),cap,bands⟩,
    b.unit,fun _ l => b.near _ (sub l)⟩

theorem narrow_cost (p : Setup c ε η J) :
    ∃ B : ℕ, ∀ {Q : Sample R3 χ → Prop} {f}, Stable Q →
      Guard.Pays (Framed Q c J) f → Guard.Pays (Narrow Q c) (fun l => B*f l) := by
  obtain ⟨B,r⟩ := facing_cost (χ:=χ) p
  obtain ⟨C,d⟩ := Paths.direction_cost (χ:=χ) p.pos p.cap
  refine ⟨C*B,?_⟩
  intro Q f h v
  simp only [Nat.mul_assoc]
  refine d (r h v) ?_
  rintro S ⟨w,a,t,m,z⟩
  refine ⟨a,t,m,z,?_⟩
  intro I sub N e near d l
  refine ⟨h.face (h.sub w sub) N,a,t,N,(m.sub sub).face N,fun _ r => z _ (sub r),d,l,e,?_⟩
  intro i mi x k
  let V := ((S.L x).face N).u
  change 3 ≤ 4*inner ℝ N V
  have b := real_inner_le_norm N (N-V)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,e,norm_sub_rev] at b
  have u : ‖V-N‖ ≤ c/2 := near i mi x k
  linarith only [u,b,p.tiny]

theorem reduce_cost_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (p : Setup c ε η J) :
    ∃ (B : ℕ) (u : ℕ → ℕ), Agreement.Bound j₀ u ∧ ∀ {Q : Sample R3 χ → Prop} {f}, Stable Q →
      Guard.Pays (Framed Q c J) f → Guard.Pays Q (fun l => 2*(B*f l + u l)) := by
  have pc := p.pos
  obtain ⟨B,r⟩ := narrow_cost (χ:=χ) p
  obtain ⟨u,b,s⟩ := all_breadths_at V P pv pz (show 0 < c/64 by positivity)
  refine ⟨B,u,b,?_⟩
  intro Q f h v
  refine ((r h v).either (g:=u) s).layers (fun _ => 2) ?_
  intro S w
  obtain ⟨u,e⟩ := Precision.widths S
  obtain ⟨a,m,_⟩ := Paths.measurements (S:=S) (d₀:=S.d) (h₀:=u) (fun _ f => ⟨rfl,e _ f⟩)
  let k := fun i => decide (64*a i ≤ c)
  refine ⟨Bool,k,(card_le_univ _).trans (by decide : Fintype.card Bool ≤ 2),?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · exact Or.inl ⟨h.sub w sub,a,_,m.sub sub,fun _ l =>
      of_decide_eq_true ((mem_fiber.mp l).2.trans z)⟩
  right
  intro j l
  have m₀ : ¬64*a j ≤ c := fun x => z ((mem_fiber.mp l).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub l)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub l)).le

theorem reduce_cost (V : Motion χ) (P : Angles χ) (p : Setup c ε η J) :
    ∃ (B : ℕ) (u : ℕ → ℕ), Repetition.Small u ∧ ∀ {Q : Sample R3 χ → Prop} {f}, Stable Q →
      Guard.Pays (Framed Q c J) f → Guard.Pays Q (fun l => 2*(B*f l + u l)) := by
  obtain ⟨B,u,b,r⟩ := reduce_cost_at V P (V.slow _).iterated P.slow.iterated p
  exact ⟨B,u,b.small,r⟩

namespace Stable
variable (h : Stable Q₀)
include h

theorem facing (p : Setup c ε η J) (v : Guard.Bound (Framed Q₀ c J)) :
    Guard.Bound (Facing Q₀ c) := by
  obtain ⟨B,r⟩ := facing_cost (χ:=χ) p
  obtain ⟨f,s,d⟩ := v
  exact ⟨_,(Repetition.Small.const B).mul s,r (f:=f) h d⟩

theorem narrow (p : Setup c ε η J) (v : Guard.Bound (Framed Q₀ c J)) :
    Guard.Bound (Narrow Q₀ c) := by
  obtain ⟨B,r⟩ := narrow_cost (χ:=χ) p
  obtain ⟨f,s,d⟩ := v
  exact ⟨_,(Repetition.Small.const B).mul s,r (f:=f) h d⟩

theorem reduce (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (v : Guard.Bound (Framed Q₀ c J)) : Guard.Bound Q₀ := by
  obtain ⟨B,u,b,r⟩ := reduce_cost V P p
  obtain ⟨f,s,d⟩ := v
  exact ⟨_,(Repetition.Small.const 2).mul (((Repetition.Small.const B).mul s).add b),r (f:=f) h d⟩

end Stable

end
end Voronoi.Flight
