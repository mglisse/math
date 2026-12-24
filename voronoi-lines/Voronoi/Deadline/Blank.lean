import Voronoi.Deadline.Touched

/-!
# Four demands for a common decision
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

structure Common (F : Bool → Family u α β) (last : ι → ι) (color : ι → κ) : Prop where
  schedule : ∀ a, Schedule (F a) last
  agrees : ∀ a, Agrees (F a) last color
  equal : ∀ a b i, vertex (F a) true i = vertex (F b) true i

def pole (F : Bool → Family u α β) (e : Bool × β) := ((F e.1).port e.2).2

def row (F : Bool → Family u α β) (a : Bool) (i : ι) := (a,(F a).row i)

def badge (F : Bool → Family u α β) (color : ι → κ) (a : Bool) (i : ι) :=
  (row F a i,color i)

variable [Fintype ι]

abbrev Query (u : ι → ℕ) (β κ : Type) := Atom ((Bool × β) × κ) (Bool × β) (Date u)

/-- One demand for every pair of alternatives. -/
def ask (F : Bool → Family u α β) (color : ι → κ) (x y : Query u β κ) :=
  ∃ (i : ι) (a b : Bool), x = .inl (badge F color a i) ∧ y = .inr (row F b i,day u i)

variable {P : α → Finset (Date u)}

theorem Common.hit (g : Common F last color) (a b : Bool) (i : ι) :
    Hit (F a) last P i ↔ Hit (F b) last P i := by
  rw [Hit,Hit,g.equal a b i]

variable [Fintype β]

def store (F : Bool → Family u α β) (last : ι → ι) (color : ι → κ)
    (P : α → Finset (Date u)) :=
  (univ : Finset (Bool × β)).biUnion fun e =>
    (flags (F e.1) last color P e.2).image (Prod.mk e)

theorem have_badge {a : Bool} (h : Hit (F a) last P i) :
    badge F color a i ∈ store F last color P :=
  mem_biUnion.mpr ⟨row F a i,mem_univ _,mem_image_of_mem _ (hit_flag h color)⟩

theorem Common.meets (g : Common F last color) {B : Bool → β → Finset (Date u)}
    (cover : ∀ a i, ¬Hit (F a) last P i → ∃ j ∈ B a ((F a).row i),
      day u i ∈ Rounding.window (P (vertex (F a) true i)) j) :
    Suitable (pole F) (ask F color) (store F last color P) (fun e => B e.1 e.2) P := by
  rintro _ _ ⟨i,a,b,rfl,rfl⟩
  by_cases q : Hit (F a) last P i
  · exact .inl (have_badge q)
  exact .inr (cover b i (mt (g.hit b a i).mp q))

variable [Fintype α]

theorem Common.cost (g : Common F last color) (p : ∀ a, Budget (F a) last L M) :
    (store F last color P).card ≤ 2 * bill L M (weight P) := by
  let T (e : Bool × β) := flags (F e.1) last color P e.2
  have k (a) := flag_cost (g.schedule a) (g.agrees a) (p a) P
  refine card_biUnion_le.trans ((sum_le_sum (fun e _ =>
    show ((T e).image (Prod.mk e)).card ≤ (T e).card from card_image_le)).trans ?_)
  rw [Fintype.sum_prod_type,Fintype.sum_bool,two_mul]
  exact Nat.add_le_add (k _) (k _)

end
end Voronoi.Deadline
