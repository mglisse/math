import Voronoi.OneBand.Costs
import Voronoi.Breadth.Angular

/-!
# The common graph with one fixed small scale for the near contact
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}
open Ribbon (Edges Rows)
variable {m₀ L₀ D₀ : ℕ}

/-- A near contact in the chosen metric. Only the comparison of ordered
pairs of steps needs the stronger hypothesis on its position. -/
structure Tied (S : Sample R3 χ) (φ : Scale) (ε s D : ℝ)
    (i : Finset S.label) (x y z : S.label) : Prop extends Pin S ε s D i x y z where
  measured : dist (φ (S.Q i z)) (φ 0) ≤ s

structure Ready (S : Sample R3 χ) (φ : Scale) (ε η J s : ℝ) (w : Finset S.label → ℝ)
    (F : S.label → S.label → Prop) (n : ℕ) : Prop where
  rows : ∃ U : Fin n → Finset (Finset S.label),
    (∀ ⦃t u⦄, t < u → ∀ i ∈ U t, ∀ j ∈ U u, J*S.r i ≤ S.r j ∨ 16384*w i < η*w j) ∧
    ∀ x y, F x y → ∀ t, ∃ i ∈ U t, ∃ z, Tied S φ ε s (w i) i x y z

theorem pinned {j₀ : ℕ} (P : Angles χ)
    (pz : Agreement.Bound j₀ P.labels) (p : Setup c ε η J) (high : 100*c ≤ (P.atQ 0).δ) (n : ℕ) :
    ∃ (m : ℕ) (f : ℕ → ℕ), Agreement.Bound j₀ f ∧ ∀ q (S : Sample R3 χ) w (tag : Keys S n) val φ s F,
      Course S c ε η J w tag val φ →
      Ready S φ ε η J s w F (m+1) → Sparse univ F q (f (levels S.n)) := by
  obtain ⟨K,g⟩ := wide_gap p.pos (P.atQ 0).K
  obtain ⟨D,pack⟩ := Spatial.packing ℝ K
  let m := amount D (P.atQ 0).b
  let b := Fintype.card (Fin n)*(m*2)
  refine ⟨b,_,(Agreement.Bound.const (Fintype.card (Fin n)^(b+1))).mul pz,?_⟩
  rintro q S w tag val φ s F course ⟨U,sep,ok⟩
  let step := fun (k : Fin n) t x y =>
    ∃ i ∈ U t, ∃ z, Tied S φ ε s (w i) i x y z ∧ tag i z = k
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card (Fin n)*(m*2))) ?_ ?_
  · intro x y g v
    obtain ⟨i,m,z,e⟩ := ok _ _ g v
    exact ⟨_,i,m,z,e,rfl⟩
  intro k r
  let G := fun x y => F x y ∧ ∀ t, step k (r t) x y
  choose i l z a d using fun t (e : Edges S G) => e.property.2 t
  let t := fun v e => val (i v e) (z v e)
  have turn ⦃v u⦄ (lt : v < u) (e f) :
      Turns c (w (i v e)) (S.r (i v e)) (S.r (i u f))
        (normal S (i v e) (z v e)) (normal S (i u f) (z u f)) (t v e) (t u f) := by
    have b := a v e
    have c := a u f
    refine course.turn _ b.hit.mem _ b.mem _ c.hit.mem _ c.mem ((d v e).trans (d u f).symm)
      ?_ ?_ (sep (r.strictMono lt) _ (l _ _) _ (l _ _))
    · refine (dist_triangle_right _ _ (φ 0)).trans ?_
      linarith only [b.measured,c.measured,b.small]
    refine (dist_triangle_right _ _ (φ 0)).trans ?_
    linarith only [b.measured,c.measured,c.small]
  exact Steps.graph (F:=G) (n:=m) (s:=s) (w:=w) (ε:=ε) (η:=η) (J:=J) P q g high pack
    ⟨p,course.aligned,course.cap,course.lower,i,z,t,fun v e => (a v e).toPin,
      fun _ _ h e f => (turn h e f).swing,fun _ _ h e => .inl (turn h e e).band⟩ le_rfl

end
end Voronoi.Breadth
