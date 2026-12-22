import Voronoi.ContactOrder.Lists

/-!
# Normalizing one group without changing the set of possible vertex names
-/

namespace Voronoi.Banded

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {g : Finset S.label → ℕ} {scale : ℕ → ℝ}

/-- Groups with their order and the unit of length for each group. -/
structure Plan (S : Sample R3 χ) where
  group : Finset S.label → ℕ
  unit : ℕ → ℝ
  pos : ∀ l, 0 < unit l
  size : ∀ i ∈ S.M, S.r i ∈ Set.Icc (unit (group i)) (2*unit (group i))

namespace Plan

variable (p : Plan S)

def block (v : ℕ) : Sample R3 χ :=
  (S.within (S.M.filter fun j => p.group j = v) (filter_subset _ _)).scaled (p.pos v)

theorem member {v : ℕ} : i ∈ (p.block v).M ↔ i ∈ S.M ∧ p.group i = v :=
  mem_filter

theorem single (v : ℕ) : band (p.block v) := by
  change ∀ i : Finset S.label, i ∈ (p.block v).M → S.r i / p.unit v ∈ Set.Icc (1:ℝ) 2
  intro i h
  obtain ⟨m,e⟩ := p.member.mp h
  rw [← e]
  refine ⟨(one_le_div (p.pos _)).mpr (p.size i m).1,
    (div_le_iff₀ (p.pos _)).mpr (p.size i m).2⟩

theorem holds {v : ℕ} (a : visits (S:=S) e i) (h : p.group i = v) :
    visits (S:=p.block v) e i := by
  exact ⟨p.member.mpr ⟨a.mem,h⟩,a.left,a.right,a.ne⟩

abbrev idx (c : Time S) := p.group (mark S c)

def data (x : S.label) (a : Time S) : Data :=
  if x ∈ mark S a then point (p.block (p.idx a)) x (mark S a)
  else 0

variable {u v : Time S}

theorem correct (h : x ∈ mark S u) (d : p.idx u = n) :
    p.data x u = point (p.block n) x (mark S u) := by
  subst n
  exact if_pos h

end Plan
end
end Voronoi.Banded
