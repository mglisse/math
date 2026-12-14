import Voronoi.Exponent.Nearest
import Voronoi.Exponent.Colors

/-!
# Marking and coloring exact winning sets

For each set choose a center and a prescription of distinct roles.
Some coloring of all labels retains at least a 1/256 fraction for
sets of size three or four. Restricting to two colors gives the
strict pair witnesses used in the graph tests.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count
open scoped Classical

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S : Finset α} {M U : Finset (Finset α)}
variable {k : ℕ} {x y : α}

/-- Here k is the number of supporters beyond the tested pair. -/
def Family (L : α → Site E) (M : Finset (Finset α)) (k : ℕ) : Prop :=
  ∀ S ∈ M, S.card = k+2 ∧ ∃ X, Exact L S X

/-- A direction tangent to the bisector which improves the score
of the pair relative to every other tied site in the test. -/
def Visible (L : α → Site E) (V : Finset α) (X : E) (i j : α) : Prop :=
  ∃ v, inner ℝ v ((L i).foot X) = inner ℝ v ((L j).foot X) ∧
    ∀ z ∈ V, z ≠ i → z ≠ j → (L z).score X = (L i).score X →
      inner ℝ v ((L z).foot X) < inner ℝ v ((L i).foot X)

/-- The price of discarding bad centers in a test on s labels.
The first term counts repeated feet and the second isolated ties. -/
def checkPrice (d s : ℕ) := s^2*2 + 2^s*d

structure Recorded (d : ℕ) (L : α → Site E) (M : Finset (Finset α))
    (X : Finset α → E) (c : α → Fin (k+2)) : Prop where
  separate : ∀ S ∈ M, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (L i).foot (X S) ≠ (L j).foot (X S)
  once : ∀ U ∈ M, ∀ W ∈ M, X U = X W → ∀ i ∈ U, ∀ j ∈ U, i ≠ j → i ∈ W → j ∈ W → U = W
  tests : ∀ V : Finset α, ∃ Z : Finset E, Z.card ≤ checkPrice d V.card ∧
    ∀ S ∈ M, X S ∉ Z → ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ∈ V → j ∈ V →
      (∀ l ∈ V, c l = c i ∨ c l = c j) → Visible L V (X S) i j

abbrev Checks (χ : Option ℕ) (L : α → Site E) (M : Finset (Finset α))
    (X : Finset α → E) (c : α → Fin (k+2)) : Prop :=
  match χ with
  | none => True
  | some d => Recorded d L M X c

theorem Checks.sub {χ : Option ℕ} {X : Finset α → E} {c : α → Fin (k+2)}
    (h : Checks χ L M X c) (u : U ⊆ M) : Checks χ L U X c := by
  cases χ
  · trivial
  · rename_i d
    change Recorded d L M X c at h
    refine ⟨fun _ a => h.separate _ (u a),fun _ a _ b => h.once _ (u a) _ (u b),?_⟩
    intro V
    obtain ⟨Z,p,b⟩ := h.tests V
    exact ⟨Z,p,fun _ m => b _ (u m)⟩

structure Colored (L : α → Site E) (M : Finset (Finset α)) (k : ℕ)
    (χ : Option ℕ := none) where
  center : Finset α → E
  radius : Finset α → ℝ
  diameter : Finset α → ℝ
  color : α → Fin (k+2)
  size : ∀ S ∈ M, S.card = k+2
  mark : ∀ S ∈ M, Mark L S (center S) (radius S) (diameter S) χ
  inj : ∀ S ∈ M, Set.InjOn color (S : Set α)
  checks : Checks χ L M center color

def Roles (M : Finset (Finset α)) (k : ℕ) (f : Finset α → α → Fin (k+2)) : Prop :=
  ∀ S ∈ M, Set.InjOn (f S) (S : Set α)

theorem Family.roles (h : Family L M k) : ∃ f, Roles M k f := by
  have role (S : Finset α) : ∃ f : α → Fin (k+2), S ∈ M → Set.InjOn f (S : Set α) := by
    by_cases hs : S ∈ M
    · let g := Fintype.equivFinOfCardEq (show Fintype.card S = k+2 by
        simpa using (h _ hs).1)
      refine ⟨fun x => if hx : x ∈ S then g ⟨x,hx⟩ else 0,?_⟩
      intro _ x hx y hy eq
      simp only [dif_pos (show x ∈ S from hx),dif_pos (show y ∈ S from hy)] at eq
      exact congrArg Subtype.val (g.injective eq)
    · exact ⟨fun _ => 0, fun h => (hs h).elim⟩
  choose f good using role
  exact ⟨f,good⟩

theorem Family.data (h : Family L M k) (sk : Skew L) :
    ∃ (X : Finset α → E) (r d : Finset α → ℝ), ∀ S ∈ M, Mark L S (X S) (r S) (d S) := by
  have data (S : Finset α) : ∃ X r d, S ∈ M → Mark L S X r d := by
    by_cases hs : S ∈ M
    · obtain ⟨size,X,w⟩ := h _ hs
      obtain ⟨r,d,m⟩ := w.mark sk (by omega)
      exact ⟨X,r,d,fun _ => m⟩
    · exact ⟨0,0,0,fun h => (hs h).elim⟩
  choose X r d good using data
  exact ⟨X,r,d,good⟩

theorem Family.color [Fintype α] (h : Family L M k) (sk : Skew L)
    {f : Finset α → α → Fin (k+2)} (role : Roles M k f) :
    ∃ c : α → Fin (k+2), M.card ≤ (k+2)^(k+2) * (Color.kept M f c).card ∧
      ∃ s : Colored L (Color.kept M f c) k, s.color = c := by
  obtain ⟨c,ret⟩ := Color.retain M (fun S hs => (h S hs).1) f
  obtain ⟨X,r,d,good⟩ := h.data sk
  rw [Fintype.card_fin] at ret
  refine ⟨c,ret,⟨X,r,d,c,fun _ hs => (h _ (mem_filter.mp hs).1).1,
    fun _ hs => good _ (mem_filter.mp hs).1,?_,trivial⟩,rfl⟩
  intro S hs x hx y hy eq
  obtain ⟨mem,agree⟩ := mem_filter.mp hs
  exact role S mem hx hy ((agree _ hx).symm.trans (eq.trans (agree _ hy)))

theorem Family.retain [Fintype α] (h : Family L M k) (sk : Skew L) (small : k ≤ 2) :
    ∃ U ⊆ M, M.card ≤ 256*U.card ∧ Nonempty (Colored L U k) := by
  obtain ⟨f,r⟩ := h.roles
  obtain ⟨c,ret,s,_⟩ := h.color sk r
  have b : (k+2)^(k+2) ≤ 256 := by interval_cases k <;> decide
  exact ⟨_,filter_subset _ _,ret.trans (Nat.mul_le_mul_right _ b),⟨s⟩⟩

namespace Colored

variable (s : Colored L M k)

include s in
theorem family : Family L M k := fun S hs => ⟨s.size _ hs,s.center S,(s.mark _ hs).wins⟩

theorem complete {χ : Option ℕ} (s : Colored L M k χ) (h : S ∈ M) (b : Fin (k+2)) : ∃ x ∈ S, s.color x = b := by
  have e : S.image s.color = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn (s.inj S h),card_univ,Fintype.card_fin,s.size S h])
  exact mem_image.mp (e.symm ▸ mem_univ b)

theorem pair (h : S ∈ M) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    s.color x ≠ s.color y ∧
    (L x).score (s.center S) = (L y).score (s.center S) ∧
    ∀ z, (s.color z = s.color x ∨ s.color z = s.color y) → z ≠ x → z ≠ y →
      (L z).score (s.center S) < (L x).score (s.center S) := by
  have w := (s.mark S h).wins
  refine ⟨fun e => ne (s.inj S h hx hy e),w.tie hx hy,?_⟩
  intro z choice dx dy
  exact Exact.strict w hx (fun hz => choice.elim
    (fun e => dx (s.inj S h hz hx e)) (fun e => dy (s.inj S h hz hy e)))

end Colored

end Voronoi.Exponent.Nearest
