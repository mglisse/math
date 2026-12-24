import Voronoi.TwoScales.Along
import Voronoi.Subsets.Tag

/-!
# Projecting subsets of the copied labels
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

variable [LinearOrder β] {marks : Finset S.label → Finset β}
variable {U V : Finset β} {A₀ : Finset (Finset β)} {u₀ v₀ : β}
variable {γ : Type} {z₀ : Finset S.label → Finset S.label → γ}

structure Part (S : Sample R3 χ) (marks : Finset S.label → Finset β) (U : Finset β) : Prop where
  subset : ∃ i ∈ S.M, U ⊆ marks i
  size : 2 ≤ U.card

namespace Part
variable (h : Names S.M π₀ name marks) (p : Part S marks U)
include h p
omit [Fintype β]

theorem back : (U.image π₀).card = U.card ∧ ∀ i ∈ S.M, U ⊆ marks i → U.image π₀ ⊆ i := by
  constructor
  · obtain ⟨i,m,l⟩ := p.subset
    have e : ((marks i).image π₀).card = (marks i).card := by rw [h.back i m,h.size i m]
    exact card_image_iff.mpr ((card_image_iff.mp e).mono l)
  intro i m l
  exact (image_mono π₀ l).trans (h.back _ m).le

theorem pair (a : u₀ ∈ U) (b : v₀ ∈ U) (l : u₀ < v₀) :
    π₀ u₀ < π₀ v₀ ∧ name (π₀ u₀) (π₀ v₀) = u₀ ∧ name (π₀ v₀) (π₀ u₀) = v₀ := by
  obtain ⟨i,m,s⟩ := p.subset
  have t := h.pair i m (u₀,v₀) (mem_two.mpr ⟨s a,s b,l⟩)
  exact ⟨(mem_two.mp t.1).2.2,t.2⟩

theorem recover (a : u₀ ∈ U) (b : v₀ ∈ U) (d : u₀ ≠ v₀) :
    name (π₀ u₀) (π₀ v₀) = u₀ := by
  rcases d.lt_or_gt with l|l
  · exact (p.pair h a b l).2.1
  exact (p.pair h b a l).2.2

theorem sub (q : Part S marks V) (l : U.image π₀ ⊆ V.image π₀) : U ⊆ V := by
  intro u m
  have z : 1 < U.card := p.size
  obtain ⟨v,a,b⟩ := exists_mem_ne z u
  obtain ⟨u',m',e⟩ := mem_image.mp (l (mem_image_of_mem π₀ m))
  obtain ⟨v',a',r⟩ := mem_image.mp (l (mem_image_of_mem π₀ a))
  have d : u' ≠ v' := by
    intro w
    exact b (card_image_iff.mp (p.back h).1 a m (r.symm.trans ((congrArg π₀ w.symm).trans e)))
  have o := q.recover h m' a' d
  rw [e,r,p.recover h m a b.symm] at o
  exact o.symm ▸ m'

theorem lift (m : (x,y) ∈ two (U.image π₀)) :
    ∃ e ∈ two U, Prod.map π₀ π₀ e = (x,y) := by
  obtain ⟨a,b,l⟩ := mem_two.mp m
  obtain ⟨u,mu,rfl⟩ := mem_image.mp a
  obtain ⟨v,n,rfl⟩ := mem_image.mp b
  have r : u < v := by
    rcases lt_trichotomy u v with h₀|rfl|h₀
    · exact h₀
    · exact l.false.elim
    exact (l.not_ge (p.pair h n mu h₀).1.le).elim
  exact ⟨(u,v),mem_two.mpr ⟨mu,n,r⟩,rfl⟩

end Part

end
end Voronoi.TwoScales
