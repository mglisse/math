import Voronoi.RunLists.Keys

/-!
# A pair occurs at most once at each copy of a line
-/

namespace Voronoi.RunLists

open Finset Timeline Tickets Branches CellLists Compression StarTriples Endpoint
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν Z : Type}
variable {I J : Finset ι} {i j : ι} {E W : Finset Z} {z u v : Z}
variable {p q r : ι → γ} {e : ι → α × α} {k : ι → κ} {R R' : ι → ι → Prop}
variable {x y : ι → τ} {w w' : γ → τ} {t : ι → ν}
variable {b n C D K L h m N F : ℕ}
variable {V : Bool → Z → β} {l : Z → α × α} {X : Fin b → Z → ι} {a : Bool}
variable {A : α × α → Finset ν} {P : α → Finset ν}

variable {f : Z → (α × α) × κ} [LinearOrder τ]

namespace Trace

variable (s : Trace I x e k X V f)
include s

theorem observed [Fintype Z] (run : Tickets.Unique I x e k b)
    (rel : ∀ i ∈ I, ∀ j ∈ I, e i = e j → k i = k j → R i j) :
    Observed I x e R X V (Prod.fst ∘ f) univ := by
  refine ⟨⟨fun a u v _ _ => s.fixed a u v,?_⟩,fun i z _ => s.mem i z,fun i z _ => s.label i z,
    fun i j z _ => rel _ (s.mem i z) _ (s.mem j z) ((s.label i z).trans (s.label j z).symm)
      ((s.key i z).trans (s.key j z).symm),
    fun a i j lt u _ v _ => s.ord a i j lt u v⟩
  intro a j l
  apply card_le_one.mpr
  intro u m v n
  obtain ⟨_,u₀,u₁⟩ := mem_filter.mp m
  obtain ⟨_,v₀,v₁⟩ := mem_filter.mp n
  exact s.same run (u₀.trans v₀.symm) (u₁.trans v₁.symm)

theorem visible [Fintype Z] (i : Fin b) (t : ι → ν)
    (inj : Function.Injective fun z => (f z,t (X i z))) :
    Fintype.card Z ≤ I.card := by
  have g : Function.Injective (X i) := by
    intro u v h
    apply inj
    have z : f u = f v := Prod.ext
      ((s.label i u).symm.trans (h ▸ s.label i v))
      ((s.key i u).symm.trans (h ▸ s.key i v))
    exact Prod.ext z (congrArg t h)
  rw [← card_univ]
  exact card_le_card_of_injOn (X i) (fun u _ => s.mem i u) g.injOn

end Trace

end
end Voronoi.RunLists
