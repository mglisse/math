import Voronoi.Deadline.Blank

/-!
# Simultaneous records or directions
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {F : Bool → Family u α β}
variable [Fintype ι] [Fintype β]

abbrev Tables (F : Bool → Family u α β) (color : ι → κ) (M L : ℕ) :=
  Access (pole F) (ask F color) M L

def Both (z : Tables F color M L) (i : ι) :=
  ∀ a, badge F color a i ∈ z.keep

omit [Fintype β] in
theorem ready (z : Tables F color M L) (i : ι) (h : ¬ Both z i) (b : Bool) :
    z.ready (row F b i) (day u i) := by
  obtain ⟨a,n⟩ := not_forall.mp h
  have g : ask F color (.inl (badge F color a i)) (.inr (row F b i,day u i)) :=
    ⟨i,a,b,rfl,rfl⟩
  exact (z.satisfies _ _ g).resolve_left n

variable [Fintype α]

theorem Common.contract (g : Common F last color) (p : ∀ a, Budget (F a) last L M) :
    Contract (pole F) (ask F color) M (16*L) := by
  intro P
  choose B cost blank use using fun a => cover (g.schedule a) (p a) P
  refine ⟨_,_,g.meets use,?_,?_⟩
  · intro x i h
    apply le_trans _ (show (0:ℕ) ≤ 2 from Nat.zero_le _)
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e m
    obtain ⟨w,r⟩ := mem_filter.mp m
    have eq := mem_rows.mp w
    rw [← eq] at h
    exact blank e.1 e.2 i r h
  · refine (Nat.add_le_add (d:=bill L M (weight P) + bill L M (weight P)) (g.cost (P:=P) p) ?_).trans_eq ?_
    · rw [weight,Fintype.sum_prod_type,Fintype.sum_bool]
      exact Nat.add_le_add (cost true) (cost false)
    · unfold bill
      ring

theorem Common.tables [Fintype κ] [Nonempty ι] (g : Common F last color)
    (p : ∀ a, Budget (F a) last L M) (m : Fintype.card β ≤ M) :
    Nonempty (Tables F color M (rate (16*L))) := by
  haveI : Nonempty β := Nonempty.map (F false).row ‹Nonempty ι›
  exact (g.contract p).access (lt_of_lt_of_le Fintype.card_pos
    m)

end
end Voronoi.Deadline
