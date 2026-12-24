import Voronoi.Vista.Path
import Voronoi.ContactOrder.Words

/-!
# Allowing the sign on long edges to depend on the observation
-/

namespace Voronoi.Vista

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z w : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T W K R ρ κ η J : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Watch Arena Departure
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {b : Frame R3} {G : Fin n → S.label → ℝ} {a₁ a₂ : Fin n → ℝ}
variable {u v t₀ : Fin n}
open Rim Endpoint Timeline
variable {ι μ : Type} {E V : Finset (ι × ι)} {L : ι → S.label} {name : ι × ι → μ}
variable {r : Fin n → ι × ι → Finset S.label} {d₀ : Fin n → ι × ι → ℝ}
variable {M : ℕ} {a c l' g' : ι × ι}

def length (χ : Option ℕ) := 2*need χ+1

def cost (M n : ℕ) := (M+(M+M))*(2*2^n)

structure ListTest (s : Scene f) (e : Bool) (b : Frame R3)
    (a₁ a₂ : Fin n → ℝ) (E : Finset (ι × ι)) (L : ι → S.label)
    (name : ι × ι → μ) (M : ℕ)
    (r : Fin n → ι × ι → Finset S.label) (d₀ : Fin n → ι × ι → ℝ) : Prop where
  windows : Axial.Windows patternFormat a₁ a₂
  entry : ∀ u, ∀ a ∈ E,
    Entry s e b (Pointer.sense (Rim.sign f e (r u a))) (a₁ u) (a₂ u) (d₀ u a) (r u a) (L a.1) (L a.2)
  copy : ∀ u v, ∀ a ∈ E, ∀ c ∈ E, a.2 = c.2 → s.coarse (r u a) = s.coarse (r v c)
  label : ∀ u v, ∀ a ∈ E, ∀ c ∈ E, L a.1 = L c.1 → L a.2 = L c.2 →
    s.coarse (r u a) = s.coarse (r v c) → name a = name c
  price : ∀ h x y, (E.filter fun a => Endpoint.side h a = x ∧ name a = y).card ≤ M
  close : ∀ u v, ∀ a ∈ E, ∀ c ∈ E, a.1 = c.1 →
    dist (S.Q (r u a) (L a.1)) (S.Q (r v c) (L a.1)) ≤
      90*max (Rim.size s (r u a)) (Rim.size s (r v c))
  shift : ∀ u v t₀ : Fin n, u < v → v < t₀ → ∀ a ∈ E, ∀ c ∈ E, a.1 = c.1 →
    Rim.size s (r u c) < Rim.size s (r v a) →
    -(Pointer.sense (Rim.sign f e (r v a))*Rim.station S (L a.1) (r v a) (r u c)) ≤
      S.d (r v a)/1000+100*Rim.size s (r u c)

theorem bound [Fintype ι] (h : ListTest s e b a₁ a₂ E L name M r d₀) (z : length χ ≤ n) :
    Cheap E (cost M n) := by
  let code := fun a i => Rim.sign f e (r i a)
  have w : Fintype.card Bool * need χ < n := by
    rw [Fintype.card_bool]
    exact z
  unfold cost
  rw [←Fintype.card_bool]
  refine ContactOrder.words code w ?_
  rintro V y ⟨a,p⟩ t same
  let ε₀ := Pointer.sense (code a (t 0))
  have g : Rows s e b ε₀ (a₁ ∘ t) (a₂ ∘ t) V L name M (r ∘ t) (d₀ ∘ t) := by
    refine ⟨Pointer.sense_abs _,h.windows.sub t,?_,?_,?_,?_,?_,?_⟩
    · intro u c q
      rw [show ε₀ = Pointer.sense (code c (t u)) from congrArg Pointer.sense (same a p c q 0 u)]
      exact h.entry _ _ (y q)
    · exact fun _ _ _ l _ m => h.copy _ _ _ (y l) _ (y m)
    · exact fun _ _ _ l _ m => h.label _ _ _ (y l) _ (y m)
    · exact fun k x z => (card_le_card (filter_subset_filter _ y)).trans (h.price k x z)
    · exact fun _ _ _ l _ m => h.close _ _ _ (y l) _ (y m)
    · intro u v j r₀ r₁ c l d m
      rw [show ε₀ = Pointer.sense (code c (t v)) from congrArg Pointer.sense (same a p c l 0 v)]
      exact h.shift _ _ _ (t.strictMono r₀) (t.strictMono r₁) c (y l) d (y m)
  exact g.weighted (Nat.le_succ _)

end
end Voronoi.Vista
