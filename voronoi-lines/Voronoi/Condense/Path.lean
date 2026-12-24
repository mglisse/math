import Voronoi.Tickets.Three

/-!
# The first recorded cell on a path below a given one
-/

namespace Voronoi.Condense

open Finset Tickets
open scoped Classical
noncomputable section

variable {ι α γ : Type} [PartialOrder γ]
variable {I : Finset ι} {e : ι → α × α} {p q : ι → γ}
variable {i j : ι} {A B : γ} {H : Finset ((α × α) × γ)}

structure First (H : Finset ((α × α) × γ)) (e : ι → α × α) (p q : ι → γ)
    (i : ι) (A : γ) : Prop where
  mem : (e i,A) ∈ H
  top : p i < A
  bot : A ≤ q i
  skip : ∀ B, (e i,B) ∈ H → p i < B → B ≤ A → A ≤ B

theorem first (h : (e i,q i) ∈ H) (l : p i < q i) : ∃ A, First H e p q i A := by
  let D := (H.image Prod.snd).filter fun z => (e i,z) ∈ H ∧ p i < z ∧ z ≤ q i
  have n : D.Nonempty := ⟨q i,mem_filter.mpr ⟨mem_image_of_mem Prod.snd h,h,l,le_rfl⟩⟩
  obtain ⟨A,u⟩ := exists_minimal n
  obtain ⟨m,r,s⟩ := (mem_filter.mp u.1).2
  exact ⟨A,m,r,s,fun B v w a =>
    u.2 (mem_filter.mpr ⟨mem_image_of_mem Prod.snd v,v,w,a.trans s⟩) a⟩

theorem First.same (u : First H e p q i A) (v : First H e p q j A)
    (x : e i = e j) (c : p i ≤ p j) (b : (e j,p j) ∈ H) : p i = p j := by
  rw [←x] at b
  exact c.eq_or_lt.resolve_right fun h => v.top.not_ge (u.skip _ b h v.top.le)

end
end Voronoi.Condense
