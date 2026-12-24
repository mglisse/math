import Voronoi.Mount.Divide
import Voronoi.Ribbon.Stack

/-!
# Choosing the common spatial coordinates
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Time S}

theorem numbers {α β : Type} [Finite α] (f : α → β) :
    ∃ c : α → ℕ, ∀ i j, f i = f j ↔ c i = c j := by
  letI : Fintype (Set.range f) := (Set.finite_range f).fintype
  let v : α → Set.range f := fun i => ⟨f i,Set.mem_range_self i⟩
  let e := Fintype.equivFin (Set.range f)
  refine ⟨fun i => (e (v i)).val, fun i j => ?_⟩
  exact ⟨fun h => congrArg (fun x => (e x).val) (show v i = v j from Subtype.ext h),
    fun h => congrArg Subtype.val (e.injective (Fin.ext h))⟩

theorem prepare (x : Overlay.Realizes S.M (Guard.band S) E m J C) :
    ∃ p : Base S E, Overlay.Test S.M p.key m J C := by
  obtain ⟨w,t,r⟩ := x
  obtain ⟨c,h⟩ := numbers w
  obtain ⟨p,hp⟩ := Ribbon.plan (S:=S) (c:=c)
    (fun i a j b d => r i a j b ((h _ _).mpr d))
  obtain ⟨R,l⟩ := p.unit_exists
  obtain ⟨a,o,y⟩ := Overlay.separate w R
  refine ⟨⟨p,fun i => a • w i,?_,R,l,?_⟩,t.dilate o⟩
  · intro i j
    rw [hp,←h]
    exact ⟨Overlay.injective o,fun d => congrArg (a • ·) d⟩
  exact fun i j d => y i j (fun v => d (congrArg (a • ·) v))

end
end Voronoi.Mount
