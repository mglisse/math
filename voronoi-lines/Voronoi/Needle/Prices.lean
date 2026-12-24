import Voronoi.Needle.Local

/-!
# Combining the local estimates at one common price
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Powers Tickets
variable {R₀ : Trio (Finset S.label) S.label}

/-- The height parameter is fixed before the uniform estimates
are applied. A larger price can accommodate further tests. -/
def Uniform (F : ℕ → ℕ → Prop) (cost : (ℕ → ℕ) → Prop := Repetition.Small) :=
  ∃ f : ℕ → ℕ, cost f ∧ ∀ h N, f h ≤ N → F h N

theorem Uniform.and {Λ : (ℕ → ℕ) → Prop} [Costs Λ] {F G : ℕ → ℕ → Prop} (x : Uniform F Λ) (y : Uniform G Λ) :
    Uniform (fun h N => F h N ∧ G h N) Λ := by
  obtain ⟨f,p,a⟩ := x
  obtain ⟨g,q,b⟩ := y
  exact ⟨_,Costs.add p q,fun h N v => ⟨a h N ((Nat.le_add_right ..).trans v),
    b h N ((Nat.le_add_left ..).trans v)⟩⟩

theorem Uniform.fixed (Λ : (ℕ → ℕ) → Prop) [Costs Λ] (m : ℕ) : Uniform (fun _ N => m ≤ N) Λ :=
  ⟨_,Costs.constant m,fun _ _ h => h⟩

theorem Uniform.const (m : ℕ) : Uniform (fun _ N => m ≤ N) :=
  ⟨_,Repetition.Small.const m,fun _ _ h => h⟩

structure Prices (S : Sample R3 χ) (t : Finset S.label → ℝ)
    (R : Trio (Finset S.label) S.label) (N : ℕ) : Prop where
  band : R.Local S.M (Guard.band S) N
  travel : ∀ I, I ⊆ S.M → ∀ T : ℝ, (∀ i ∈ I, S.d i ≤ 2*T ∧ T ≤ t i) →
    I.card ≤ R.width I * N

variable {N₀ : ℕ}

theorem Prices.sub (u : Prices S t R₀ N₀) (j : I ⊆ S.M) :
    Prices (S.within I j) t R₀ N₀ :=
  ⟨u.band.sub j,fun _ v => u.travel _ (v.trans j)⟩

theorem Prices.moves (u : Prices S t R₀ N₀) :
    Origins.Travel S.M R₀ S.d t N₀ := by
  intro I j T y
  exact u.travel _ j T fun i m =>
    ⟨by linarith only [(y i m).1,S.positive_d _ (j m)],(y i m).2⟩

theorem Prices.localAt {ι : Type} (u : Prices S t R₀ N₀) (p : Finset S.label → ι)
    (L : ι → ℝ) (fit : ∀ i ∈ S.M, S.d i ≤ 2*L (p i) ∧ L (p i) ≤ t i) :
    R₀.Local S.M p N₀ := by
  intro J j same
  rcases J.eq_empty_or_nonempty with z|⟨i,m⟩
  · simp [z]
  exact u.travel _ j (L (p i)) fun k y => by rw [same _ m _ y]; exact fit _ (j y)

def Available (h N : ℕ) :=
  ∀ {S : Sample R3 χ} {a t n K R}, levels S.n = h → Roles S a n K R →
    Measurements S a t → Prices S t R N

theorem prices_at (j₀ : ℕ) : Uniform (Available (χ:=χ)) (Agreement.Bound j₀) := by
  obtain ⟨f,s,y⟩ := single_at j₀
  obtain ⟨g,c,u⟩ := travel_at j₀ (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨_,s.add c,?_⟩
  intro h N a₀ S a t n K R e v m
  rw [← e] at a₀
  exact ⟨fun _ j same => (y v _ j same).trans
    (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans a₀)),
    fun _ j _ l => (u v m _ j _ l).trans (Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans a₀))⟩

theorem prices : Uniform (Available (χ:=χ)) := by
  obtain ⟨f,s,y⟩ := prices_at (χ:=χ) 1
  exact ⟨f,s.small,y⟩

end
end Voronoi.Needle
