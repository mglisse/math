import Voronoi.Paths.Caps

/-!
# The maximum transverse distance fixes both scales
-/

namespace Voronoi.Paths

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
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}
variable {root : Finset S.label → Finset S.label}
variable {x' y' : S.label}

def Fits (K : ℝ) (S : Sample R3 χ) := ∃ a t, Measurements S a t ∧ Growth S K a t

theorem all_paths (V : Motion χ) (P : Angles χ) (pk : 2 ≤ K) :
    Guard.Bound (χ:=χ) (Fits K) := by
  let c := min (min 1 (P.atQ 0).δ) (1/K) / 128000000
  have v := (P.atQ 0).pos
  have kp : 0 < K := by linarith
  have pc : 0 < c := by unfold c; positivity
  have b : 128000000*c ≤ min (min 1 (P.atQ 0).δ) (1/K) := by unfold c; linarith
  obtain ⟨l,u⟩ := le_min_iff.mp b
  obtain ⟨e,g⟩ := le_min_iff.mp l
  have small : K*c ≤ 1 := by
    rw [le_div_iff₀' kp] at u
    linarith only [u,mul_pos kp pc]
  obtain ⟨ε,η,J,p⟩ := Setup.make pc (by linarith only [pc,e])
  have hi := all_breadths V P (show 0 < c/64 by positivity)
  have lo := thin (directed V P p (by linarith only [pc,g]) e pk small) pc p.cap
  refine lo.split hi ?_
  rintro S ⟨a,t,m,w⟩
  let k := fun i => decide (64*a i ≤ c)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · left
    exact ⟨a,t,m.sub sub,w.sub sub,fun _ h =>
      of_decide_eq_true ((mem_fiber.mp h).2.trans z)⟩
  right
  intro j h
  have m₀ : ¬64*a j ≤ c := fun x => z ((mem_fiber.mp h).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub h)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub h)).le

variable {α : Type} {h₀ d₀ : Finset S.label → ℝ}

def Law (K : ℝ) (d h : Finset α → ℝ) (i j : Finset α) :=
  K*d i ≤ d j → 2*h i ≤ h j ∧ 2*(d i^2/h i) ≤ d j^2/h j

def Width (L : α → Site R3) (i : Finset α) (X : R3) (h : ℝ) :=
  (∃ x ∈ i, ∃ y ∈ i, h ≤ ‖(L x).residual ((L y).foot X)‖) ∧
  ∀ x ∈ i, ∀ y ∈ i, ‖(L x).residual ((L y).foot X)‖ ≤ h

theorem measurements
    (q : ∀ i ∈ S.M, d₀ i = S.d i ∧ Width S.L i (S.X i) (h₀ i)) :
    ∃ a, Measurements S a (fun i => d₀ i^2/h₀ i) ∧
      ∀ i ∈ S.M, a i*S.d i = h₀ i ∧ 0 < h₀ i := by
  let a := fun i => h₀ i/S.d i
  have eq (i) (mi : i ∈ S.M) : a i*S.d i = h₀ i :=
    div_mul_cancel₀ _ (S.positive_d _ mi).ne'
  have band (i) (mi : i ∈ S.M) : Aspect.BandAt S.L 1 (a i) i (S.X i) (S.d i) := by
    unfold Aspect.BandAt BroadAt
    rw [one_mul,eq _ mi]
    exact (q _ mi).2
  have pos (i) (mi : i ∈ S.M) : 0 < a i := by
    have d : Aspect.Band (S.within {i} (singleton_subset_iff.mpr mi)) 1 (a i) := by
      intro j m
      rw [mem_singleton.mp m]
      exact band _ mi
    have b : S.d i ≤ 2*a i*S.r i := d.short (mem_singleton_self i)
    have z := pos_of_mul_pos_left ((S.positive_d _ mi).trans_le b) (S.positive_r _ mi).le
    linarith only [z]
  have hw (i) (mi : i ∈ S.M) : 0 < h₀ i :=
    (mul_pos (pos _ mi) (S.positive_d _ mi)).trans_eq (eq _ mi)
  refine ⟨a,⟨pos,?_,?_,band⟩,fun i m => ⟨eq _ m,hw _ m⟩⟩
  · intro i mi
    exact div_pos (pow_pos ((q _ mi).1.symm ▸ S.positive_d _ mi) _) (hw _ mi)
  · intro i mi
    unfold a
    rw [(q _ mi).1]
    have d := S.positive_d _ mi
    have e := hw _ mi
    field_simp

theorem fits (q : ∀ i ∈ S.M, d₀ i = S.d i ∧ Width S.L i (S.X i) (h₀ i))
    (law : ∀ i ∈ S.M, ∀ j ∈ S.M, Law K d₀ h₀ i j) :
    Fits K S := by
  obtain ⟨a,m,e⟩ := measurements q
  have g (i) (mi : i ∈ S.M) (j) (mj : j ∈ S.M) (b : K*S.d i ≤ S.d j) :
      2*h₀ i ≤ h₀ j ∧ 2*(d₀ i^2/h₀ i) ≤ d₀ j^2/h₀ j := by
    apply law _ mi _ mj
    rwa [(q _ mi).1,(q _ mj).1]
  refine ⟨a,_,m,?_,fun _ mi _ mj b => (g _ mi _ mj b).2⟩
  intro i mi j mj b
  rw [(e _ mi).1,(e _ mj).1]
  exact (g _ mi _ mj b).1

end
end Voronoi.Paths
