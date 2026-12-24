import Voronoi.Cylinder.Arbitrary
import Voronoi.Exposure.Loss

/-!
# The cylinder comparison after the path has been chosen
-/

namespace Voronoi.CylinderTest

open Finset Exponent Exponent.Nearest Departure Reach Cylinder
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {C : Gauge}
variable {n m q l D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {r S A B ε θ : ℝ} {X Y O Q N T : R3}

def span (D : ℕ) := patternFormat.count+1+10+(D+D+D)
def rows (D : ℕ) := Axial.need (span D)

theorem rows_pos (D : ℕ) : 0 < rows D := by unfold rows Axial.need Axial.halves; omega

/-- Only three edges of a path on at most four labels need strict
wins. Each edge can be missing on D steps on the given test. -/
def Observed (D : ℕ) (V : Finset ι) (L : ι → Site R3) (f : Frame R3)
    (O : R3) (S : ℝ) (l₀ z₀ : Fin n → ℝ) (a b : ι) :=
  ∀ U ⊆ V, U.card ≤ 4 → a ∈ U → b ∈ U →
    Usually D (fun k => Event U L f O S (l₀ k) (z₀ k) a b)

theorem exclude (h : Chart V L f l₀ z₀) (e : Fin (span D) ↪o Fin n)
    (ma : a ∈ V) (mb : b ∈ V) (mc : c ∈ V) (md : d ∈ V)
    (ab : a ≠ b) (ac : a ≠ c) (cb : c ≠ b) (bd : b ≠ d) (cd : c ≠ d)
    (first : Observed D V L f O S l₀ z₀ a b) (mid : Observed D V L f O S l₀ z₀ c b)
    (last : Observed D V L f O S l₀ z₀ c d)
    (ord : ∀ k, Axial.stat f L l₀ (e k) a ≤ Axial.stat f L l₀ (e k) c ∧
      Axial.stat f L l₀ (e k) c ≤ Axial.stat f L l₀ (e k) b ∧
      Axial.stat f L l₀ (e k) b ≤ Axial.stat f L l₀ (e k) d) : False := by
  let U : Finset ι := {a,b,c,d}
  have sub : U ⊆ V := by simpa [U,insert_subset_iff] using And.intro ma ⟨mb,mc,md⟩
  have cap : U.card ≤ 4 := by
    unfold U
    exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) _)) _)
  have x := first U sub cap (by simp [U]) (by simp [U])
  have y := mid U sub cap (by simp [U]) (by simp [U])
  have z := last U sub cap (by simp [U]) (by simp [U])
  obtain ⟨t,u⟩ := Exposure.suborder (((x.and y).and z).sub e.injective)
    (m:=patternFormat.count+1+10) le_rfl
  have v : Chart U L f l₀ z₀ :=
    ⟨h.windows,h.top,fun _ _ i j => h.dir (sub i) (sub j),
      fun _ i => h.axis (sub i),fun k _ i => h.tilt k (sub i)⟩
  let w := t.trans e
  have check : Review U L f O S (l₀ ∘ w) (z₀ ∘ w) a b c d :=
    ⟨v.sub w,by simp [U],by simp [U],by simp [U],by simp [U],ab,ac,cb,bd,cd,
      fun k => (u k).1.1,fun k => (u k).1.2,fun k => (u k).2,fun k => ord (t k)⟩
  exact check.exclude le_rfl

theorem edges (h₀ : Chart V L f l₀ z₀) (many : rows D ≤ n)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ ⦃i j⦄, (i,j) ∈ E ∨ (j,i) ∈ E → Observed D V L f O S l₀ z₀ i j) :
    E.card ≤ 12 * V.card := by
  apply Axial.edge_count (h₀.windows.affine f L) _ _ many ends
  · intro e a b c d ab cb cd ac bd le
    exact exclude h₀ e (mem_product.mp (ends ab)).1 (mem_product.mp (ends ab)).2
      (mem_product.mp (ends cd)).1 (mem_product.mp (ends cd)).2
      (diff _ ab) ac (diff _ cb) bd (diff _ cd)
      (obs (.inl ab)) (obs (.inl cb)) (obs (.inl cd)) le
  intro e a b c d ab cb cd ac bd le
  exact exclude h₀ e (mem_product.mp (ends cd)).2 (mem_product.mp (ends cd)).1
    (mem_product.mp (ends ab)).2 (mem_product.mp (ends ab)).1
    (diff _ cd).symm bd.symm (diff _ cb).symm ac.symm (diff _ ab).symm
    (obs (.inr cd)) (obs (.inr cb)) (obs (.inr ab))
    (fun k => ⟨neg_le_neg_iff.mp (le k).2.2,neg_le_neg_iff.mp (le k).2.1,
      neg_le_neg_iff.mp (le k).1⟩)

end
end Voronoi.CylinderTest
