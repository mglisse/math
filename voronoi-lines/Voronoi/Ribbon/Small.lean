import Voronoi.Ribbon.Run

/-!
# Restricting to views in one cap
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

def still (A : Series S S.d n K) (x y : S.label) :=
  ∀ t, ∃ i ∈ A.part t, Spot S i x y

theorem small_test (V : Motion χ) (P : Angles χ) (c ε M : ℝ) :
    ∃ (n : ℕ) (f : ℕ → ℕ), Slow f ∧ ∀ q (S : Sample R3 χ) h θ K, 20100 ≤ K → 20100 ≤ tol ε*K → SiteData P S c ε M h θ →
      ∀ A : Series S S.d n K, Ahead A ε M → Sparse univ (still A) q (f (levels S.n)) := by
  let p := P.atQ 0
  obtain ⟨k₀,z,sz⟩ := mesh R3 1 (half_pos p.pos)
  let α := Fin k₀
  let l := Fintype.card α
  let n₀ := V.need*(p.b+1)
  let n := l*n₀+1
  refine ⟨n,_,(Slow.const (l^n)).mul ((V.slow V.need).add ((Slow.const V.need).mul P.slow)),?_⟩
  intro q S h θ K pk r₁ w A ahead
  let step := fun (e : α) t x y => ∃ i ∈ A.part t, Spot S i x y ∧ z (view S i) = e
  refine Sparse.steps step (Nat.lt_succ_self (l*n₀)) ?_ ?_
  · intro x y g v
    obtain ⟨i,m,e⟩ := g v
    exact ⟨_,i,m,e,rfl⟩
  intro tag r
  let G := fun x y => still A x y ∧ ∀ t, step tag (r t) x y
  by_cases ne : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  let B := fun t => (A.part (r t)).filter fun i => z (view S i) = tag ∧ Pose S i
  have pick (x y) (d : G x y) (t) :
      ∃ i ∈ B t, Spot S i x y ∧ z (view S i) = tag := by
    obtain ⟨i,h,b,c⟩ := d.2 t
    exact ⟨i,mem_filter.mpr ⟨h,c,b.toPose⟩,b,c⟩
  have sub (t) : B t ⊆ A.part (r t) := filter_subset _ _
  let Y : Series S S.d (n₀+1) K := ⟨B,fun t => (sub t).trans (A.sub _),by
    obtain ⟨x,y,d⟩ := ne
    intro t
    obtain ⟨i,h,_⟩ := pick _ _ d t
    exact ⟨i,h⟩,
    fun _ _ e _ h _ k => A.gaps (r.strictMono e) _ (sub _ h) _ (sub _ k)⟩
  have sep : Ahead Y ε M := fun _ _ e _ h _ k =>
    ahead _ _ (r.strictMono e) _ (sub _ h) _ (sub _ k)
  refine blocks V q w sep pk r₁ (F:=G) ⟨?_,?_⟩
  · intro x y d t
    obtain ⟨i,h,a,_⟩ := pick _ _ d t
    exact ⟨i,h,a⟩
  rintro i j ⟨t,h⟩ ⟨u,b⟩
  obtain ⟨_,l,c⟩ := mem_filter.mp (show i ∈ B t from h)
  obtain ⟨_,r,d⟩ := mem_filter.mp (show j ∈ B u from b)
  exact (sz _ _ c.unit.le d.unit.le (l.trans r.symm)).le

end
end Voronoi.Ribbon

