import Voronoi.Azimuth.Check
import Voronoi.Bundle.Directions
import Voronoi.Registers.Stack

/-!
# Testing any prescribed angular list using returns on both lines
-/

namespace Voronoi.Azimuth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

/-- A label used as competitor has two observations with a common partner. -/
def Active (S : Sample R3) (N : R3) (s T : ℝ) (z : S.label) :=
  ∃ j l, Again S z j l ∧ dist (normal S j z) N ≤ s ∧ T ≤ dist (normal S l z) N

/-- At each step we only need one end of the edge to give the turn. -/
def Pick (S : Sample R3) (p : Axial.Parameters) (N : R3) (s T B a b : ℝ) (x y : S.label) :=
  ∃ i k, S.Hit i x y ∧ S.Hit k x y ∧ dist (normal S k x) N ≤ s ∧ dist (normal S k y) N ≤ s ∧
    let δ := dist (normal S i x) N
    0 < δ ∧ 4*δ ≤ p.ε ∧ 2*B ≤ δ ∧ 100*s ≤ δ ∧ 100*δ ≤ T ∧
      S.d i ≤ p.ε*(S.r i*δ/4) ∧ a ≤ δ/8 ∧ 4*δ ≤ b

theorem Pick.roles (a : Pick S p N s T B α β x y) : S.color x ≠ S.color y := by
  obtain ⟨_,_,u,_⟩ := a
  exact u.ne_color

theorem Pick.test (a : Pick S p N s T B α β x y)
    (unit : ‖N‖ = 1) (c : Check S B (p.ε/16)) (V : Finset S.label)
    (roles : ∀ z ∈ V, S.color z = S.color x ∨ S.color z = S.color y)
    (live : ∀ z ∈ V, Active S N s T z) :
    Axial.InStep V S.L N x y p.ε α β := by
  obtain ⟨i,k,g,y₀,e,_,d,u,v,start,stop,f,l,h⟩ := a
  refine witness unit g V roles rfl d u f ?_ l h
  intro z m
  obtain ⟨j,o,b,short,long⟩ := live z m
  exact c.near ⟨y,g,y₀⟩ b rfl v
    ((mul_le_mul_of_nonneg_left e (by norm_num)).trans start)
    ((mul_le_mul_of_nonneg_left short (by norm_num)).trans start)
    (stop.trans long)

theorem panel (C₀ : Axial.Mesh p) {l₀ z₀ : Fin C₀.steps → ℝ}
    (unit : ‖N‖ = 1) (c : Check S B (p.ε/16)) (I : Axial.Intervals p l₀ z₀)
    (live : ∀ ⦃x y⦄, F x y → Active S N s T x ∧ Active S N s T y)
    (choose : ∀ ⦃x y⦄, F x y → ∀ u, Pick S p N s T B (l₀ u) (z₀ u) x y) :
    Sparse univ F q (16*(4*C₀.cost)) := by
  refine Sample.by_roles (S:=S) (fun _ _ h => (choose h ⟨0,Nat.succ_pos _⟩).roles) ?_
  intro r t n
  let V := univ.filter (fun z => (S.color z = r ∨ S.color z = t) ∧ Active S N s T z)
  refine C₀.sparse (left:=fun z => S.color z = r) unit I (directions S V) ?_ ?_ ?_
  · rintro x y ⟨e,g,h⟩
    exact ⟨mem_filter.mpr ⟨mem_univ _,.inl e,(live h).1⟩,
      mem_filter.mpr ⟨mem_univ _,.inr g,(live h).2⟩⟩
  · rintro x y ⟨e,g,_⟩
    exact ⟨e,fun b => n (b.symm.trans g)⟩
  rintro x y ⟨e,g,h⟩ u
  exact (choose h u).test unit c V (fun _ m => by rw [e,g]; exact (mem_filter.mp m).2.1)
    (fun _ m => (mem_filter.mp m).2.2)

/-- Use a fixed name at each winning contact for all lists. The count
within a list charges just the incident names. -/
def Checks (p : Axial.Parameters) (S : Sample R3) (B : ℝ) (n C : ℕ) :=
  ∃ (ι : Type) (v : S.label → S.label → ι) (t : Finset S.label → S.label → ι),
    Registers.Coherent S v t ∧
    ∀ {s T N} {F : S.label → S.label → Prop} {l z : Fin n → ℝ},
      ‖N‖ = 1 → Axial.Intervals p l z →
      (∀ ⦃x y⦄, F x y → Active S N s T x ∧ Active S N s T y) →
      (∀ ⦃x y⦄, F x y → ∀ u, Pick S p N s T B (l u) (z u) x y) →
      ∀ E : Finset (S.label × S.label), (∀ e ∈ E, F e.1 e.2) → Registers.Rate v E C

/-- An ordinary sparse graph test needs just one name per original label. -/
theorem Checks.single {C : ℕ}
    (h : ∀ {s T N} {F : S.label → S.label → Prop} {l z : Fin n → ℝ},
      ‖N‖ = 1 → Axial.Intervals p l z →
      (∀ ⦃x y⦄, F x y → Active S N s T x ∧ Active S N s T y) →
      (∀ ⦃x y⦄, F x y → ∀ u, Pick S p N s T B (l u) (z u) x y) →
      Sparse univ F (levels S.n) C) :
    Checks p S B n (Orders.density C) := by
  refine ⟨Unit,fun _ _ => (),fun _ _ => (),fun _ _ _ _ => rfl,?_⟩
  intro s T N F l z unit I active pick E sub
  exact Registers.from_cheap (Orders.cheap (h unit I active pick) S.rank_size sub) _

/-- The order on normal directions uses the geometry only through this test
for a single list of separated annuli. Its price may depend on the input size. -/
structure Test (p : Axial.Parameters) where
  property : Sample R3 → ℝ → Prop
  sub : ∀ {S : Sample R3} {B I} (s : I ⊆ S.M), property S B → property (S.within I s) B
  face : ∀ {S B} N, property S B → property (Bundle.orient S N) B
  steps : ℕ
  fee : ℕ → ℕ
  slow : Slow fee
  run : ∀ {S B}, property S B → Checks p S B steps (fee (levels S.n))

end
end Voronoi.Azimuth
