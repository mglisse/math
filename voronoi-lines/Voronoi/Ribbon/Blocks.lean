import Voronoi.Ribbon.Least

/-!
# A block either supplies two moving contacts or a list of turns
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

def index (b m : ℕ) (u : Fin b) (t : Fin (m+1)) : Fin (b*(m+1)+1) :=
  ⟨u.val*(m+1)+t.val,by
    have z := Nat.mul_le_mul_right (m+1) u.isLt
    rw [Nat.succ_mul] at z
    omega⟩

theorem same {b m : ℕ} (u : Fin b) : StrictMono (index b m u) :=
  fun _ _ lt => Fin.lt_def.mpr (Nat.add_lt_add_left lt _)

theorem later {b m : ℕ} {u v : Fin b} (lt : u < v) (t s : Fin (m+1)) :
    index b m u t < index b m v s := by
  have z := Nat.mul_le_mul_right (m+1) (show u.val+1 ≤ v.val from lt)
  rw [Nat.succ_mul] at z
  change u.val*(m+1)+t.val < v.val*(m+1)+s.val
  omega

def tol (ε : ℝ) := ε/1000000

theorem Setup.tiny (p : Setup P c ε M) : tol ε ≤ 1/100 := by
  unfold tol
  linarith only [p.limit]

theorem Setup.pos (p : Setup P c ε M) : 0 < tol ε := div_pos p.pe (by norm_num)

def Ahead (A : Series S S.d n K) (ε M : ℝ) :=
  ∀ t v, t < v → ∀ i ∈ A.part t, ∀ j ∈ A.part v, ∀ z ∈ j, ‖S.Q j z‖ ≤ tol ε*S.d j →
    jump M*‖S.X i‖ ≤ ‖S.X j‖

structure Row (P : Angles χ) (S : Sample R3 χ) (A : Series S S.d n K)
    (F : S.label → S.label → Prop) : Prop where
  spot : ∀ ⦃x y⦄, F x y → ∀ t, ∃ i ∈ A.part t, Spot S i x y
  views : ∀ ⦃i j⦄, (∃ t, i ∈ A.part t) → (∃ t, j ∈ A.part t) →
    ‖view S i-view S j‖ ≤ (P.atQ 0).δ/2

theorem close_list (q : ℕ) (w₀ : SiteData P S c ε M h θ)
    {A : Series S S.d n K} (a : Ahead A ε M)
    (r : Fin ((P.atQ 0).b+1) → Fin n) (mono : StrictMono r)
    (small : ∀ t, ∀ i ∈ A.part (r t), d ≤ tol ε*S.d i)
    (p : Row P S A F) :
    Sparse univ (fun x y => F x y ∧ ∀ t, ∃ i ∈ A.part (r t),
      Spot S i x y ∧ ∃ z ∈ i, ‖S.Q i z‖ ≤ d) q (P.labels (levels S.n)) := by
  let G := fun x y => F x y ∧ ∀ t, ∃ i ∈ A.part (r t),
      Spot S i x y ∧ ∃ z ∈ i, ‖S.Q i z‖ ≤ d
  choose i m l b using fun t (e : Edges S G) => e.property.2 t
  have limit (t e) : d ≤ S.d (i t e)/100 := by
    linarith only [small t _ (m t e),mul_le_mul_of_nonneg_right w₀.tune.tiny (l t e).pd.le]
  refine graph (F:=G) q w₀ ⟨i,l,?_,?_,?_⟩
  · intro t e
    obtain ⟨z,hz,g⟩ := b t e
    exact ⟨z,hz,g.trans (limit t e)⟩
  · intro t v e f
    exact p.views ⟨_,m t e⟩ ⟨_,m v f⟩
  intro t v lt e f
  obtain ⟨z,hz,g⟩ := b v f
  exact ⟨a _ _ (mono lt) _ (m t e) _ (m v f) z hz (g.trans (small _ _ (m v f))),
    z,hz,by linarith only [g,limit t e,(l t e).pd]⟩

end
end Voronoi.Ribbon

