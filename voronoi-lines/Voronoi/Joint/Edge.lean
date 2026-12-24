import Voronoi.Joint.Lift

/-!
# A cyclic matching for each row
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

namespace Family

variable {G : Type} [AddCommGroup G]
variable (f : Family u α β) (g : β ↪ G)

abbrev Site (α G : Type) := Bool × α × G

def edge (z : β × G) : Site α G × Site α G :=
  ((false,(f.port z.1).1,z.2),(true,(f.port z.1).2,z.2 + g z.1))

theorem edge_inj : Function.Injective (f.edge g) := by
  intro x y e
  have a : x.2 = y.2 := congrArg (fun z => z.1.2.2) e
  have b : x.2 + g x.1 = y.2 + g y.1 := congrArg (fun z => z.2.2.2) e
  rw [a] at b
  exact Prod.ext (g.injective (add_left_cancel b)) a

def forget (z : Site α G) := z.2.1

variable [Fintype β] [Fintype G]

theorem matching {name : Site α G × Site α G → β}
    (exact_name : ∀ z, name (f.edge g z) = z.1) :
    f.Matching (univ.image (f.edge g)) forget name := by
  constructor
  · intro e he a
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    rw [exact_name]
    cases a <;> rfl
  · rintro x y u v
    obtain ⟨z,_,e⟩ := mem_image.mp u
    obtain ⟨w,_,r⟩ := mem_image.mp v
    have e₁ : false = x.1 := congrArg (fun a => a.1.1) e
    have e₂ : true = x.1 := congrArg (fun a => a.2.1) r
    exact Bool.false_ne_true (e₁.trans e₂.symm)
  · intro a e he w hw q r
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    obtain ⟨y,_,rfl⟩ := mem_image.mp hw
    rw [exact_name,exact_name] at r
    refine congrArg (f.edge g) (Prod.ext r ?_)
    cases a
    · exact congrArg (fun k => k.2.2) q
    · have l : z.2 + g z.1 = y.2 + g y.1 := congrArg (fun k => k.2.2) q
      rw [r] at l
      exact add_right_cancel l

end Family

end
end Voronoi.Joint
