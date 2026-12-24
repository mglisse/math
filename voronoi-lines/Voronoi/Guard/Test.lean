import Voronoi.Guard.Protect

/-!
# The graph test passed to restrictions and sublists
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

/-- A pair of marks that would force a protected contact. -/
structure Clash (S : Sample R3 χ) (J γ ρ : ℝ) (i s : Finset S.label) : Prop
    extends Pair S J ρ i s where
  short : 100000*S.d i ≤ ρ*S.d s
  small : ∃ x ∈ s, ‖S.Q s x‖ ≤ γ*S.d s

theorem Clash.extend {h : F ⊆ S.M} (a : Clash (S.within F h) J γ ρ i s) : Clash S J γ ρ i s :=
  ⟨a.toPair.within,a.short,a.small⟩

/-- Only steps with distinct indices must avoid this configuration. -/
def Separate (J γ ρ : ℝ) (D : Series S S.d b K) :=
  ∀ t u, t < u → ∀ i ∈ D.part t, ∀ j ∈ D.part u, ¬ Clash S J γ ρ i j

theorem Separate.take {D : Series S S.d b K} (h : Separate J γ ρ D) (w : m ≤ b) (p : R ≤ K) :
    Separate J γ ρ (D.take w p) :=
  fun i j l => h (Fin.castLE w i) (Fin.castLE w j) l

theorem Separate.sub {D : Series S S.d b K} (e : Separate J γ ρ D)
    {h : F ⊆ S.M} {Z : Series (S.within F h) (S.within F h).d m R} (a : Fin m → Fin b)
    (inc : StrictMono a) (sub : ∀ t, Z.part t ⊆ D.part (a t)) :
    Separate J γ ρ Z :=
  fun _ _ lt _ hi _ hj w => e _ _ (inc lt) _ (sub _ hi) _ (sub _ hj) w.extend

/-- A diameter test under a restriction only on pairs of steps. -/
def Test (J γ ρ : ℝ) (T : Sample R3 χ → Prop) (cost : (ℕ → ℕ) → Prop := Slow) : Prop :=
  ∃ (R : ℝ) (b : ℕ) (f : ℕ → ℕ), cost f ∧
    ∀ q S, T S → ∀ D : Series S S.d b R, Separate J γ ρ D →
       Sparse univ D.record q (f (levels S.n))

variable {T W : Sample R3 χ → Prop}

variable {Λ : (ℕ → ℕ) → Prop}

theorem Test.free (t : Repeated (χ:=χ) T Λ) : Test (χ:=χ) J γ ρ T Λ := by
  obtain ⟨R,b,f,z,h⟩ := t
  exact ⟨R,b,f,z,fun q S a D _ => h q S a D⟩

theorem Test.either [Costs Λ] (p : Test (χ:=χ) J γ ρ T Λ) (r : Test (χ:=χ) J γ ρ W Λ) :
    Test (χ:=χ) J γ ρ (fun S => T S ∨ W S) Λ := by
  obtain ⟨K,b,_,slow,t⟩ := p
  obtain ⟨R,k,_,small,u⟩ := r
  refine ⟨max K R,b+k,_,Costs.add slow small,?_⟩
  rintro q S (h|h) D a
  · have m := Nat.le_add_right b k
    have g := le_max_left K R
    exact ((t q S h (D.take m g) (a.take m g)).mono fun _ _ e => e.take m g).grow (Nat.le_add_right _ _)
  · have m := Nat.le_add_left k b
    have g := le_max_right K R
    exact ((u q S h (D.take m g) (a.take m g)).mono fun _ _ e => e.take m g).grow (Nat.le_add_left _ _)

end
end Voronoi.Guard
