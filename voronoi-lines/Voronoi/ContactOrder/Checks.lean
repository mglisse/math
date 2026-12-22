import Voronoi.ContactOrder.Reach
import Voronoi.ContactOrder.Division

/-!
# Two finite tests suffice for long chords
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

def Checks (d₀ : ℕ) :=
  ∃ (n : ℕ) (R σ τ M θ : ℝ), 0 < n ∧ 1 ≤ R ∧ 0 < σ ∧ 0 < τ ∧ 0 < M ∧ 0 < θ ∧
  ∀ {S : Sample R3 (some d₀)} {b L : ℕ} {K η : ℝ} {H : Finset (Edge S)} {P : ListData S b K} (a : Bool),
    n ≤ b → R ≤ K → η ≤ σ → Coded P H L η → roles H → transverse P H η a →
    (∀ e ∈ H, P.D e ≤ τ) → one_large P H M ∧ few P H M θ

def CodedTest (d₀ : ℕ) :=
  ∀ L : ℕ, ∃ (m C : ℕ) (R η : ℝ), 0 < m ∧ 1 ≤ R ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {S : Sample R3 (some d₀)} {H : Finset (Edge S)} {K : ℝ} {P : ListData S m K},
      R ≤ K → Coded P H L η → roles H → Cheap H C

theorem Coded.turns (u : Coded P H L η) (p : ¬ratio P H (1/η)) :
    ∃ a : Bool, transverse P H η a := by
  unfold ratio at p
  push Not at p
  obtain ⟨a,e,h,w,g,d,c⟩ := p
  refine ⟨a,u.crossing h g d ?_⟩
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ u.good] at c
  exact c.le.trans (mul_comm _ _).le

theorem trim {M θ : ℝ} (u : P.Valid H L) (v : one_large P H M) (f : few P H M θ)
    (p : 0 < M) (s : 0 < θ) {c : ℝ → Fin n}
    (code : ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → c x = c y → ‖x-y‖ < θ/M)
    (pay : ∀ F ⊆ H, ratio P F M → Cheap F C) :
    Cheap H (n*(2*L)+(n*(2*L)+C)) := by
  refine two_parts (grows P H M false) ?_ ?_
  · intro F d g
    exact f.count (a:=true) u p s code d (fun e h => v e (d h) (g e h)) g
  intro F d g
  refine two_parts (grows P H M true) ?_ ?_
  · intro B x t
    exact f.count (a:=false) u p s code (x.trans d) (fun e h => g e (x h)) t
  intro B x t
  refine pay B (x.trans d) ?_
  intro a e h w l y
  cases a
  · exact limited (g w (x l)) (d (x h)) y.symm
  · exact limited (t w l) (d (x h)) y.symm

theorem Checks.test (t : Checks d₀) (g : SingleTest d₀) : CodedTest d₀ := by
  obtain ⟨n,R,σ,τ,M,θ,p,r,u,v,d,x,f⟩ := t
  obtain ⟨m,A,δ,_,_,w,h⟩ := local_test g
  let η := min 1 (min σ δ)
  have y : 0 < η := lt_min one_pos (lt_min u w)
  obtain ⟨a,l,z⟩ := le_min_iff.mp (show η ≤ min 1 (min σ δ) from le_rfl) |>.imp_right le_min_iff.mp
  obtain ⟨D,i⟩ := h (4/τ)
  obtain ⟨E,j⟩ := h (1/η)
  obtain ⟨C,k⟩ := h M
  obtain ⟨q,c,code⟩ := mesh ℝ M (div_pos x d)
  intro L
  refine ⟨n+m,L*D+(L*E+(q*(2*L)+(q*(2*L)+L*C))),max R A,η,Nat.add_pos_left p _,
    r.trans (le_max_left _ _),y,a,?_⟩
  intro S H K P big U B
  obtain ⟨hr,ha⟩ := max_le_iff.mp big
  have nm : m ≤ n+m := Nat.le_add_left _ _
  refine two_parts (fun e => τ ≤ P.D e) ?_ ?_
  · intro F s b
    refine i nm ha z (U.toFar.sub s) (B.sub s) ?_
    intro _ e h w t _
    rw [div_mul_eq_mul_div,le_div_iff₀ v]
    linarith only [mul_le_mul_of_nonneg_right (U.chord (s h)) v.le,b w t]
  intro F s b
  by_cases q' : ratio P F (1/η)
  · intro p
    exact (j nm ha z (U.toFar.sub s) (B.sub s) q' p).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  obtain ⟨a,turn⟩ := (U.sub s).turns q'
  obtain ⟨one,few'⟩ := f a (Nat.le_add_right _ _) hr l (U.sub s) (B.sub s) turn
    (fun e h => (lt_of_not_ge (b e h)).le)
  have t := trim (U.toValid.sub s) one few' d x code (C:=L*C)
    (fun _ w => k nm ha z (U.toFar.sub (w.trans s)) (B.sub (w.trans s)))
  intro p
  exact (t p).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end
end Voronoi.ContactOrder
