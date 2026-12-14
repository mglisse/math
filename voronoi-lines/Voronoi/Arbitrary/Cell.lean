import Voronoi.Arbitrary.Pair

/-!
# Connected features as a type
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

abbrev Cell (L : α → Site R3) := ↥(features L)

namespace Cell

variable (C : Cell L)

def labels : Finset α := C.val.1
def part : Set R3 := C.val.2
noncomputable def rep : R3 := C.property.choose

theorem win : Exact L C.labels C.rep := C.property.choose_spec.1
theorem part_eq : C.part = component L C.labels C.rep := C.property.choose_spec.2
theorem inside : C.rep ∈ C.part := C.part_eq.symm ▸ C.win.mem
theorem nonempty : C.part.Nonempty := ⟨_,C.inside⟩
theorem exact_at (h : x ∈ C.part) : Exact L C.labels x :=
  member_exact (C.part_eq ▸ h)
theorem weak_at (h : x ∈ closure C.part) : Weak L C.labels x :=
  weak_closure (C.part_eq ▸ h)
theorem pre : IsPreconnected C.part := by
  rw [C.part_eq]
  exact isPreconnected_connectedComponentIn
theorem base (h : x ∈ C.part) : C.part = component L C.labels x :=
  C.part_eq.trans (connectedComponentIn_eq (show x ∈ component L C.labels C.rep by
    rwa [← C.part_eq]))

theorem closed (h : x ∈ closure C.part) (w : Exact L C.labels x) : x ∈ C.part := by
  let V := insert x C.part
  have sub : C.part ⊆ V := Set.subset_insert _ _
  have g : V ⊆ closure C.part := Set.insert_subset h subset_closure
  have m : V ⊆ region L C.labels := Set.insert_subset w (fun _ a => C.exact_at a)
  have f := (C.pre.subset_closure sub g).subset_connectedComponentIn (sub C.inside) m
  rw [C.part_eq]
  exact f (Set.mem_insert _ _)

theorem joined (h : x ∈ C.part) (g : JoinedIn (region L C.labels) x y) : y ∈ C.part := by
  rw [C.base h]
  exact (isPreconnected_range g.somePath.continuous).subset_connectedComponentIn
    ⟨0,g.somePath.source⟩ (by rintro _ ⟨t,rfl⟩; exact g.somePath_mem t) ⟨1,g.somePath.target⟩

theorem move (h : x ∈ C.part) {A : Set R3} (p : IsPreconnected A)
    (hx : x ∈ A) (wins : ∀ z ∈ A, Exact L C.labels z) : A ⊆ C.part := by
  rw [C.base h]
  exact p.subset_connectedComponentIn hx (fun _ hz => wins _ hz)

theorem inc (h : x ∈ closure C.part) (q : Incident L C.labels x) :
    ∀ᶠ z in 𝓝 x, (Weak L C.labels z → z ∈ closure C.part) ∧
                   (Exact L C.labels z → z ∈ C.part) := by
  rw [C.part_eq] at h ⊢
  exact q _ h

variable {C} {D : Cell L}

theorem ext (s : C.labels = D.labels) (a : C.part = D.part) : C = D :=
  Subtype.ext (Prod.ext s a)

theorem common (h : x ∈ C.part) (k : x ∈ D.part) : C = D := by
  have e := (C.exact_at h).unique (D.exact_at k)
  exact ext e (by rw [C.base h,D.base k,e])

theorem common_limit (h : x ∈ closure C.part) (k : x ∈ closure D.part)
    (e : C.labels = D.labels) (q : Incident L C.labels x) : C = D := by
  rw [C.part_eq] at h
  rw [D.part_eq,← e] at k
  exact ext e (by rw [C.part_eq,D.part_eq,← e]; exact q.unique h k)

noncomputable def of_win (w : Exact L T x) : Cell L :=
  ⟨(T,component L T x),x,w,rfl⟩

end Cell

end Voronoi.Arbitrary
