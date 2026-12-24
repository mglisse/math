import Voronoi.Aspect.Order
import Voronoi.Breadth.Outer

/-!
# Uniform cost of a group with one common direction and normal cap
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

def Grouped (c J : ℝ) (S : Sample R3 χ) :=
  ∃ N θ, Beam S N θ c ∧ Common S c ∧ BandGap J S

theorem begin_course (p : Setup c ε η J) :
    ∃ n, ∀ (S : Sample R3 χ), Grouped c J S → Track S c ε η J n := by
  obtain ⟨n,L⟩ := Aspect.loans p.ph p.hc p.jp
  obtain ⟨m,z,u,f⟩ := compass p.pos
  let e := Fintype.equivFin (Fin n × Fin m)
  refine ⟨Fintype.card (Fin n × Fin m),?_⟩
  rintro S ⟨N,θ,s,cap,bands⟩
  have st : θ ≤ 1 := by linarith only [s.pt,s.size,p.cap]
  obtain ⟨w,t,g⟩ := L S N θ c s st
  choose! r a using g.cover
  have pos (i) (mi : i ∈ S.M) := (S.positive_d _ mi).trans_le (a _ mi).large
  have ok (i) (mi : i ∈ S.M) (x) (hx : x ∈ i) : ∃ V, Facing S N θ c ε J (w i) i x V :=
    facing p s cap mi hx (a i mi)
  choose! V b using ok
  let tag : Keys S (Fintype.card (Fin n × Fin m)) := fun i x => e (t i x,z (V i x))
  let val : Value S := fun i x => inner ℝ (u (z (V i x))) (normal S i x)
  refine ⟨w,tag,val,stretch N θ,s.gauge,translate s.pt,p,s.aligned,cap,bands,fun _ h => (a _ h).large,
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
  refine Aspect.turns p s.pt st mi hx mj hy (pos _ mi) (pos _ mj) f₁ f₂
    l₁ l₂ gap ?_ (fun h l => g.apart _ mi _ mj h l _ hx _ hy e₁) h₁ h₂ n₁
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with h|h|h
  · exact .inl (bands _ mi _ mj h)
  · exact .inr (.inr h)
  exact .inr (.inl (bands _ mj _ mi h))

theorem grouped (V : Motion χ) (P : Angles χ) (p : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=χ) (Grouped c J) := by
  obtain ⟨n,d⟩ := begin_course p
  exact (tracked V P (V.slow _).iterated P.slow.iterated p g d).classical_rate

end
end Voronoi.Aspect

