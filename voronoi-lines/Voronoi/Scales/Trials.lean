import Voronoi.Scales.Middle

/-!
# A common graph test for different ways of assigning diameters
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

open Synchrony

def even (v : Fin (m+1)) : Fin (m*2+1) := ⟨v.val*2,by omega⟩

theorem between {i j : Fin (m+1)} (lt : i < j) : ∃ k, even i < k ∧ k < even j :=
  ⟨⟨i.val*2+1,by omega⟩,by simp [even],by simp [even]; omega⟩

/-- Inputs for the angular test. The step relation and the additional
property of the chosen contacts are parameters of the test. -/
structure Rules (S : Sample R3 χ) (c ε η J : ℝ) (t w : Finset S.label → ℝ)
    (tag : Keys S n) (axis : Fin n → R3) (s : ℝ)
    (B : Finset S.label → S.label → S.label → S.label → Prop)
    (G : Finset S.label → Finset S.label → Prop) : Prop
    extends Criteria S c ε η J t w where
  unit : ∀ k, ‖axis k‖ = 1
  pin : ∀ ⦃i x y z⦄, B i x y z → Pin S (ε/100000) s (w i) i x y z
  check : ∀ ⦃i j x y z x' y' z' u k⦄, B i x y z → B j x' y' z' →
    (u = x ∨ u = y) → (u = x' ∨ u = y') →
    tag i z = k → tag j z' = k → G i j →
    Checked S J c η t w i z j z' (axis k)

variable {obs : Finset S.label → S.label → S.label → S.label → Prop}
variable {gap : Finset S.label → Finset S.label → Prop}

theorem rows (p : Rules S c ε η J t w tag axis s obs gap)
    (r : Ribbon.Rows S F (m*2+1)) (z : Edges F → S.label) (k : Fin n)
    (h : ∀ i e, obs (r i e) e.val.1 e.val.2 (z e))
    (col : ∀ i e, tag (r i e) (z e) = k)
    (sep : ∀ ⦃i j⦄, i < j → ∀ e f, gap (r i e) (r j f)) :
    Nonempty (LocalSteps S c (ε/100000) (η/100000) J s w F (m+1)) := by
  have ok ⦃i j⦄ (lt : i < j) ⦃x e f⦄ (u : touches x e) (v : touches x f) :
      Reading.Good c (axis k) (reading S w (r (even i) e) (z e))
        (reading S w (r (even j) f) (z f)) := by
    obtain ⟨l,a,b⟩ := between lt
    have E := h (even i) e
    have L := h l f
    have H := h (even j) f
    have g := p.check E L u v (col _ _) (col _ _) (sep a _ _)
    have d := p.check L H v v (col _ _) (col _ _) (sep b _ _)
    have w := p.check E H u v (col _ _) (col _ _) (sep (a.trans b) _ _)
    exact p.toCriteria.middle (p.pin E).hit.mem (p.pin L).hit.mem (p.pin H).hit.mem
      (by linarith only [norm_sub_le (S.Q (r l f) (z f)) (S.Q (r (even j) f) (z f)),
        (p.pin L).near,(p.pin H).near,(p.pin L).small]) g.toLater d w.test
  refine ⟨fine p.setup,p.aligned,p.cap,p.lower,fun i => r (even i),fun _ => z,axis k,p.unit k,
    fun _ _ => p.pin (h _ _),fun _ _ lt _ _ _ a b => (ok lt a b).2,?_⟩
  intro i j lt e
  have t : touches e.val.1 e := .inl rfl
  left
  exact (ok lt t t).band (S.positive_r _ (p.pin (h _ _)).hit.mem)
    (S.positive_r _ (p.pin (h _ _)).hit.mem)

def Run (c ε η J : ℝ) (n m : ℕ) (f : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) t w (tag : Keys S n) axis s B G F,
    Rules S c ε η J t w tag axis s B G →
    ∀ U : Fin (m+1) → Finset (Finset S.label),
    (∀ ⦃r r'⦄, r < r' → ∀ i ∈ U r, ∀ j ∈ U r', G i j) →
    (∀ x y, F x y → ∀ r, ∃ i ∈ U r, ∃ z, B i x y z) →
    Sparse univ F q (f (levels S.n))

theorem run (P : Angles χ) (pc : 0 < c) (high : 100*c ≤ (P.atQ 0).δ)
    (ε η J : ℝ) (n : ℕ) : ∃ m f, Slow f ∧ Run (χ:=χ) c ε η J n m f := by
  obtain ⟨m,f,l,g⟩ := local_test P pc high
  let b := Fintype.card (Bool × Fin n)*(m*2)
  refine ⟨b,_,(Slow.const (Fintype.card (Bool × Fin n)^(b+1))).mul l,?_⟩
  intro q S t w tag axis s B _ F p U sep ok
  let step := fun (k : Bool × Fin n) r x y =>
    ∃ i ∈ U r, B i x y (if k.1 then y else x) ∧
      tag i (if k.1 then y else x) = k.2
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card (Bool × Fin n)*(m*2))) ?_ ?_
  · intro x y g v
    obtain ⟨i,m,z,e⟩ := ok _ _ g v
    rcases (p.pin e).first with rfl|rfl
    · exact ⟨(false,tag i z),i,m,e,rfl⟩
    exact ⟨(true,tag i z),i,m,e,rfl⟩
  intro k r
  let G := fun x y => F x y ∧ ∀ t, step k (r t) x y
  let z := fun e : Edges G => if k.1 then e.val.2 else e.val.1
  choose i l h d using fun t (e : Edges G) => e.property.2 t
  obtain ⟨data⟩ := rows p i z k.2 h d (fun _ _ lt _ _ =>
    sep (r.strictMono lt) _ (l _ _) _ (l _ _))
  exact g q S _ _ _ _ _ G data

end
end Voronoi.Scales
