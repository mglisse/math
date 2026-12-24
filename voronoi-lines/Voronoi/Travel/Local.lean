import Voronoi.Travel.Together

/-!
# The graph test for travel at separated radii
-/

namespace Voronoi.Travel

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
open Synchrony
variable {e e' : Edges F} {b₁ b₂ : Bool} {r₀ : Ribbon.Rows S F n}

/-- Each starting mark may have its own threshold for later visits. -/
structure Ready (S : Sample R3 χ) (T : Finset S.label → ℝ) (U : R3) (F : S.label → S.label → Prop)
    (n : ℕ) : Prop where
  strides : ∀ i ∈ S.M, ∀ x ∈ i, ∃ b, Runs S (T i) i x b
  cap : Cap S U
  rows : ∃ A : Fin n → Finset (Finset S.label),
    (∀ ⦃r r'⦄, r < r' → ∀ i ∈ A r, ∀ j ∈ A r', Pace S (T i) i j) ∧
    ∀ x y, F x y → ∀ r, ∃ i ∈ A r, S.Hit i x y

def Trial (n : ℕ) (f : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) T U F, Ready S T U F n → Sparse univ F q (f (levels S.n))

/-- Every shared label advances in a direction prescribed by the earlier mark.
The two marks need not come from repetitions of the same pair. -/
structure Route (S : Sample R3 χ) (U : R3) (F : S.label → S.label → Prop) (n : ℕ) : Prop where
  cap : Cap S U
  rows : ∃ (A : Fin n → Finset (Finset S.label)) (σ : Finset S.label → S.label → Bool),
    (∀ ⦃r r'⦄, r < r' → ∀ i ∈ A r, ∀ j ∈ A r', ∀ x ∈ i, x ∈ j → Advance S i j x (σ i x)) ∧
    ∀ x y, F x y → ∀ r, ∃ i ∈ A r, S.Hit i x y

def Direct (n : ℕ) (f : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) U F, Route S U F n → Sparse univ F q (f (levels S.n))

theorem direct_at {j₀ : ℕ} (V : Motion χ) (pv : Agreement.Bound j₀ (V.price V.need)) :
    ∃ n f, Agreement.Bound j₀ f ∧ Direct (χ:=χ) (n+1) f := by
  obtain ⟨m,move₀⟩ := move V
  obtain ⟨b,⟨p⟩⟩ := net
  let l := 2*(Agreement.need (j₀+1) m)+1
  let n := Fintype.card (Bool → Bool)*l
  let f := (Agreement.Bound.sync (Fintype.card (Tests b)) j₀ m).mul pv
  refine ⟨n,_,(Agreement.Bound.const 16).mul ((Agreement.Bound.const (Fintype.card (Bool → Bool)^(n+1))).mul f),?_⟩
  rintro q S U F ⟨cap,A,σ,sep,ok⟩
  refine Sample.by_roles (S:=S) ?_ ?_
  · intro x y g
    obtain ⟨_,_,h⟩ := ok _ _ g 0
    exact h.ne_color
  intro c d diff
  let step := fun (k : Bool → Bool) t x y =>
    ∃ i ∈ A t, S.Hit i x y ∧ σ i x = k false ∧ σ i y = k true
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card (Bool → Bool)*l)) ?_ ?_
  · intro x y g t
    obtain ⟨i,u,h⟩ := ok _ _ g.2.2 t
    exact ⟨fun z => if z then σ i y else σ i x,i,u,h,rfl,rfl⟩
  intro k r
  let G := fun x y => S.RolesAt c d F x y ∧ ∀ t, step k (r t) x y
  choose i u h a z using fun t (e : Edges G) => e.property.2 t
  have side : SameSide G := by
    intro x e f v w
    let j (e : Edges G) : Edges (S.RolesAt c d F) := ⟨e.val,e.property.1⟩
    exact sameSide diff F (e:=j e) (f:=j f) v w
  have h₀ : SetUp S k G i (fun t e => S.d (i t e)) := by
    refine ⟨side,h,fun _ _ => S.positive_d _ (h _ _).mem,?_,?_⟩
    · exact fun t e b c => Aspect.span (h t e).mem ((h t e).mem_of (on_edge e c))
        ((h t e).mem_of (on_edge e b))
    intro t l lt e f b hit
    have d := sep (r.strictMono lt) _ (u _ e) _ (u _ f) _ ((h _ _).mem_of (on_edge e b))
      ((h _ _).mem_of hit)
    have eq : σ (i t e) (label e b) = k b := by cases b <;> [exact a t e; exact z t e]
    rw [eq] at d
    exact d
  exact synchronize (j₀:=j₀) cap p h₀ (fun G => move₀ q S G U k)

theorem direct (V : Motion χ) : ∃ n f, Slow f ∧ Direct (χ:=χ) (n+1) f := by
  obtain ⟨n,f,h,d⟩ := direct_at V (V.slow _).iterated
  exact ⟨n,f,h.slow,d⟩

theorem trial_at {j₀ : ℕ} (V : Motion χ) (pv : Agreement.Bound j₀ (V.price V.need)) :
    ∃ n f, Agreement.Bound j₀ f ∧ Trial (χ:=χ) (n+1) f := by
  obtain ⟨n,f,h,d⟩ := direct_at V pv
  refine ⟨n,f,h,?_⟩
  rintro q S T U F ⟨small,cap,A,sep,ok⟩
  choose! σ move using small
  refine d q S U F ⟨cap,A,σ,?_,ok⟩
  intro r l lt i mi j mj x a b
  have v := (sep lt _ mi _ mj).compare _ a b
  exact ⟨v.first,v.last,a,b,move _ v.first _ a _ v⟩

theorem trial (V : Motion χ) : ∃ n f, Slow f ∧ Trial (χ:=χ) (n+1) f := by
  obtain ⟨n,f,h,d⟩ := trial_at V (V.slow _).iterated
  exact ⟨n,f,h.slow,d⟩

end
end Voronoi.Travel
