import Voronoi.Azimuth.Count
import Voronoi.Departure.Sparse

/-!
# A point on each returning line, with one exceptional range of turns
-/

namespace Voronoi.Bearings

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

open Azimuth
variable {C₁ : Departure.Gauge} {A₁ : Departure.Net C₁}
variable {Z₁ : S.label → R3} {μ ν : ℝ} {a₁ b₁ : Fin n → ℝ}

/-- Compare two observations on the same line x. Each returns to a
central direction with its own partner. The two turns must be separated. -/
def Aligned (S : Sample R3) (B ν : ℝ) :=
  ∀ i j k l x, Again S x i k → Again S x j l →
    let u := dist (normal S i x) (normal S k x)
    let v := dist (normal S j x) (normal S l x)
    B ≤ u → 8 * dist (normal S k x) (normal S l x) ≤ u → 8 * u ≤ v →
    dist (S.Q i x) (S.Q j x) ≤ ν * max (S.r i * u) (S.r j * v)

/-- A comparison on just one selection of marks at one line. The selected
mark is the start of the return. -/
def Selected (S : Sample R3) (B ν : ℝ) (x : S.label) (J : Finset S.label → Prop) :=
  ∀ i j k l, J i → J j → Again S x i k → Again S x j l →
    let u := dist (normal S i x) (normal S k x)
    let v := dist (normal S j x) (normal S l x)
    B ≤ u → 8 * dist (normal S k x) (normal S l x) ≤ u → 8 * u ≤ v →
    dist (S.Q i x) (S.Q j x) ≤ ν * max (S.r i * u) (S.r j * v)


theorem Aligned.sub (h : Aligned S B ν) (s : I ⊆ S.M) : Aligned (S.within I s) B ν :=
  fun _ _ _ _ _ a b => h _ _ _ _ _ (a.sub s) (b.sub s)

theorem Aligned.face (N) (u : Aligned S B ν) : Aligned (Bundle.orient S N) B ν := by
  intro i j k l x a b
  simp only [normal_face,Bundle.orient_Q]
  exact u _ _ _ _ _ (a.face N) (b.face N)

def turn (S : Sample R3) (x : S.label) (i k : Finset S.label) :=
  dist (normal S i x) (normal S k x)

structure Returns (S : Sample R3) (B : ℝ) (N : R3) (s : ℝ)
    (x : S.label) (i k : Finset S.label) : Prop where
  repeats : Again S x i k
  start : dist (normal S k x) N ≤ s
  big : 16*s ≤ turn S x i k
  far : B ≤ turn S x i k

variable {J₁ : Finset S.label → Prop}

theorem Selected.compare (h : Selected S B ν x J₁)
    (u : J₁ i) (v : J₁ j) (a : Returns S B N s x i k)
    (b : Returns S B N s x j l) (ratio : 8*turn S x i k ≤ turn S x j l) :
    dist (S.Q i x) (S.Q j x) ≤ ν * max (S.r i * turn S x i k) (S.r j * turn S x j l) := by
  refine h _ _ _ _ u v a.repeats b.repeats a.far ?_ ratio
  have t := dist_triangle_right (normal S k x) (normal S l x) N
  change _ ≤ turn S x i k
  linarith only [t,a.start,b.start,a.big]

/-- Outside a factor of eight on either side of one turn, all paying
contacts are close to Z. The pole and the central radius are fixed. -/
def Centered (S : Sample R3) (B ν : ℝ) (N : R3) (s : ℝ) (x : S.label) (Z : R3) (c : ℝ)
    (J : Finset S.label → Prop) :=
  ∀ ⦃i k⦄, J i → Returns S B N s x i k → (8*turn S x i k ≤ c ∨ 8*c ≤ turn S x i k) →
    dist (S.Q i x) Z ≤ ν*(S.r i * turn S x i k)

theorem Selected.center (h : Selected S B ν x J₁) (N : R3) (s : ℝ) :
    ∃ Z c, Centered S B ν N s x Z c J₁ := by
  let A := univ.filter (fun v : Finset S.label × Finset S.label => J₁ v.1 ∧ Returns S B N s x v.1 v.2)
  let score (v : Finset S.label × Finset S.label) := S.r v.1 * turn S x v.1 v.2
  by_cases ne : A.Nonempty
  swap
  · exact ⟨0,0,fun i k u v _ => (ne ⟨(i,k),mem_filter.mpr ⟨mem_univ _,u,v⟩⟩).elim⟩
  obtain ⟨⟨j,l⟩,m,pay⟩ := A.exists_min_image score ne
  have b : J₁ j ∧ Returns S B N s x j l := (mem_filter.mp m).2
  refine ⟨S.Q j x,turn S x j l,?_⟩
  intro i k u a sep
  have small : S.r j * turn S x j l ≤ S.r i * turn S x i k :=
    pay (i,k) (mem_filter.mpr ⟨mem_univ _,u,a⟩)
  rcases sep with r|r
  · exact (h.compare u b.1 a b.2 r).trans_eq (by rw [max_eq_left small])
  rw [dist_comm]
  exact (h.compare b.1 u b.2 a r).trans_eq (by rw [max_eq_right small])

theorem Aligned.selected (h : Aligned S B ν) (x : S.label) : Selected S B ν x (fun _ => True) :=
  fun i j k l _ _ => h i j k l x

theorem Aligned.compare (h : Aligned S B ν) (a : Returns S B N s x i k)
    (b : Returns S B N s x j l) (ratio : 8*turn S x i k ≤ turn S x j l) :
    dist (S.Q i x) (S.Q j x) ≤ ν * max (S.r i * turn S x i k) (S.r j * turn S x j l) :=
  (h.selected x).compare trivial trivial a b ratio

theorem Aligned.center (h : Aligned S B ν) (N : R3) (s : ℝ) (x : S.label) :
    ∃ Z c, Centered S B ν N s x Z c (fun _ => True) :=
  (h.selected x).center N s

end
end Voronoi.Bearings
