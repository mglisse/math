import Voronoi.AngularCount.Early

/-!
# A path on three edges detects a crossing in the sublist
-/

namespace Voronoi.Axial

open Finset Exponent AngularCount Reach
open scoped Classical
noncomputable section

variable {ι : Type} {m n h : ℕ} {a b c d : ι}
variable {V : Finset ι} {E : Finset (ι × ι)}
variable {X : Fin m → ι → ℝ}

/-- A reference at b, an edge cb, and a second edge at c. -/
def Blocked (E : Finset (ι × ι)) (X : Fin m → ι → ℝ) (n : ℕ) :=
  ∀ (t : Fin n ↪o Fin m) ⦃a b c d : ι⦄, (a,b) ∈ E → (c,b) ∈ E → (c,d) ∈ E →
    a ≠ c → b ≠ d → (∀ k,
      X (t k) a ≤ X (t k) c ∧ X (t k) c ≤ X (t k) b ∧ X (t k) b ≤ X (t k) d) → False

theorem Blocked.sub (B : Blocked E X n) {F : Finset (ι × ι)} (p : F ⊆ E)
    (t : Fin h ↪o Fin m) : Blocked F (X ∘ t) n :=
  fun u _ _ _ _ ab cb cd => B (u.trans t) (p ab) (p cb) (p cd)

theorem at_one_end (A : AffineOrder X) (B : Blocked E X n) (big : 2*n+1 ≤ h)
    (ordered : ∀ ⦃x y⦄, (x,y) ∈ E → ∀ i, X i x ≤ X i y)
    (t : Fin h ↪o Fin m)
    (cb : (c,b) ∈ E) (cd : (c,d) ∈ E) (ne : b ≠ d)
    (rb : Prior (X ∘ t) (fun u v => (u,v) ∈ E) c b)
    (le : X (t (middle big)) b ≤ X (t (middle big)) d) : False := by
  obtain ⟨a,ab,diff,l⟩ := rb
  obtain ⟨s,w⟩ := persists (A.restrict t) big (x:=b) (y:=d) le
  exact B ((half big s).trans t) ab cb cd diff ne
    (fun k => ⟨l _,ordered cb _,w k⟩)

theorem one_right (A : AffineOrder X) (B : Blocked E X n) (big : 2*n+1 ≤ h)
    (ordered : ∀ ⦃x y⦄, (x,y) ∈ E → ∀ i, X i x ≤ X i y)
    (t : Fin h ↪o Fin m)
    (cb : (c,b) ∈ E) (cd : (c,d) ∈ E)
    (rb : Prior (X ∘ t) (fun u v => (u,v) ∈ E) c b)
    (rd : Prior (X ∘ t) (fun u v => (u,v) ∈ E) c d) : b = d := by
  by_contra ne
  rcases le_total (X (t (middle big)) b) (X (t (middle big)) d) with e|e
  · exact at_one_end A B big ordered t cb cd ne rb e
  · exact at_one_end A B big ordered t cd cb (Ne.symm ne) rd e

end
end Voronoi.Axial
