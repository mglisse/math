import Voronoi.Suffix.Price

/-!
# One event at the last use of a short name
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

namespace Board
variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]

structure Latest (u : ι → ℕ) (last : ι → ι) : Prop where
  name : ∀ i, f.name none i = f.name none (last i)
  high : ∀ i j, f.name none i = f.name none j → u j ≤ u (last i)
  same : ∀ i j, f.name none i = f.name none j → last i = last j

theorem latest (u : ι → ℕ) : ∃ last, f.Latest u last := by
  let S b := univ.filter fun i => f.name none i = b
  choose! w mem hi using fun b (h : (S b).Nonempty) => exists_max_image (S b) u h
  have p (i : ι) : (S (f.name none i)).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact ⟨w ∘ f.name none,fun i => (mem_filter.mp (mem _ (p i))).2.symm,
    fun i j l => hi _ (p i) _ (mem_filter.mpr ⟨mem_univ _,l.symm⟩),
    fun _ _ h => congrArg w h⟩

variable {f} {last : ι → ι} {color : ι → κ}

omit [Nonempty ι] [Fintype ι] in
theorem Latest.late (g : f.Latest u last) (i) : u i ≤ u (last i) := g.high i i rfl

omit [Nonempty ι] in
theorem Latest.size (g : f.Latest u last) :
    (univ.image last).card ≤ (univ.image (f.name none)).card :=
  Knows.card (fun _ _ _ _ e => g.same _ _ e)

theorem Latest.endpoint (g : f.Latest u last) (e : Bool) (i) :
    vertex (f.long u e) false (last i) = vertex (f.long u e) false i := by
  rw [long,f.vert,f.vert,ports,ports]
  have h := f.here (e:=e) (.inl (g.name i))
  simp only [side,Bool.false_eq_true,if_false,h]

theorem Latest.link (g : f.Latest u last) (e : Bool) (i) :
    (f.long u e).Linked (vertex (f.long u e) false i) i (last i) := by
  rw [long,f.vert]
  exact ⟨g.late _,(room (f.near_symm e)).mpr (one le_rfl (g.late _) (.inl (g.name i)))⟩

end Board

end
end Voronoi.Suffix
