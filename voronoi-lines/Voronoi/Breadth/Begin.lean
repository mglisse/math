import Voronoi.Breadth.Course

/-!
# Finite contact colors give a single scalar order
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

def plain (x : R3) := (x,x)

theorem plain_dist (x y : R3) : dist (plain x) (plain y) = dist x y := by
  simp [plain,Prod.dist_eq]

theorem plain_metric (S : Sample R3 χ) : Gauge S plain S.d := by
  refine ⟨S.positive_d,fun x y => (plain_dist x y).ge,fun _ _ _ _ _ _ _ => plain_dist _ _,?_⟩
  intro i m x l y h
  rw [plain_dist]
  exact (ordinary S).spread _ m _ l _ h

theorem plain_invariant : Invariant plain := by
  intro x y z
  rw [plain_dist,plain_dist,dist_sub_right]

theorem compass (p : 0 < c) : ∃ n, ∃ z : R3 → Fin n, ∃ d : Fin n → R3,
    ∀ x : R3, ‖x‖ = 1 → ‖d (z x)‖ = 1 ∧ ‖x-d (z x)‖ ≤ c := by
  obtain ⟨n,z,w⟩ := mesh R3 1 p
  let used := fun a => ∃ x : R3, ‖x‖ = 1 ∧ z x = a
  have t : ∀ a, used a → ∃ x : R3, ‖x‖ = 1 ∧ z x = a := fun _ h => h
  choose! d e b using t
  refine ⟨n,z,d,?_⟩
  intro x h
  have u : used (z x) := ⟨x,h,rfl⟩
  exact ⟨e _ u,(w _ _ h.le (e _ u).le (b _ u).symm).le⟩

theorem begin_course (p : Setup c ε η J) :
    ∃ n, ∀ (S : Sample R3 χ), Start c J S → Track S c ε η J n := by
  obtain ⟨n,L⟩ := loans p.ph p.hc p.jp
  obtain ⟨m,z,u,f⟩ := compass p.pos
  let e := Fintype.equivFin (Fin n × Fin m)
  refine ⟨Fintype.card (Fin n × Fin m),?_⟩
  intro S s
  obtain ⟨w,t,g⟩ := L S
  choose! r a using g.cover
  have pos (i) (mi : i ∈ S.M) := (S.positive_d _ mi).trans_le (a _ mi).large
  have ok (i) (mi : i ∈ S.M) (x) (hx : x ∈ i) : ∃ V, Useful S c ε (w i) i x V :=
    witness p s.across s.slim mi hx (a i mi)
  choose! V b using ok
  let tag : Keys S (Fintype.card (Fin n × Fin m)) := fun i x => e (t i x,z (V i x))
  let val : Value S := fun i x => inner ℝ (u (z (V i x))) (normal S i x)
  refine ⟨w,tag,val,plain,plain_metric S,plain_invariant,p,s.aligned,s.cap,s.bands,fun _ h => (a _ h).large,
    fun _ h => (a _ h).either,?_⟩
  intro i mi x hx j mj y hy eq l₁ l₂ gap
  change e (t i x,z (V i x)) = e (t j y,z (V j y)) at eq
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (e.injective eq)
  have f₁ := b _ mi _ hx
  have f₂ := b _ mj _ hy
  obtain ⟨n₁,h₁⟩ := f _ f₁.unit
  have h₂ := (f _ f₂.unit).2
  unfold val
  rw [← e₂] at h₂ ⊢
  rw [plain_dist,dist_eq_norm] at l₁ l₂
  refine turns p mi hx mj hy (pos _ mi) (pos _ mj) f₁ f₂ (s.cap _ mi _ hx _ mj _ hy)
    l₁ l₂ gap ?_ (fun h l => g.apart _ mi _ mj h l _ hx _ hy e₁) h₁ h₂ n₁
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with h|h|h
  · exact .inl (s.bands _ mi _ mj h)
  · exact .inr (.inr h)
  exact .inr (.inl (s.bands _ mj _ mi h))

end
end Voronoi.Breadth

