import Voronoi.Orders.Join
import Voronoi.Exponent.MarkFibers

/-!
# Reusing the same class numbers inside all groups
-/

namespace Voronoi.Orders

open Finset Timeline Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable [LinearOrder κ] {M N : Finset (Finset α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {E : Finset (α × α)} {T : Finset ι}
variable {r g : Finset α → ℕ} {φ : Finset α → ι} {z : Finset α → κ}
variable {b c X Y Z D m n k a : ℕ}

/-- The extra classes are counted separately before applying recovery.
A cost here affects the number of copies but not the lengths of lists. -/
def Divided (M : Finset (Finset α)) (a X : ℕ) :=
  ∃ g : Finset α → ℕ, (∀ i ∈ M, g i < a) ∧ ∀ j ∈ M.image g, Good (piece M g j) X

theorem Divided.grow (d : Divided M a X) (p : a ≤ b) (q : X ≤ Y) : Divided M b Y := by
  obtain ⟨g,i,t⟩ := d
  exact ⟨g,fun _ m => (i _ m).trans_le p,fun _ m => (t _ m).grow q⟩

theorem Divided.sub (d : Divided M a X) (p : N ⊆ M) : Divided N a X := by
  obtain ⟨g,i,t⟩ := d
  exact ⟨g,fun _ m => i _ (p m),fun j m =>
    (t _ (image_mono _ p m)).sub (piece_sub _ _ p)⟩

theorem Good.one (h : Good M X) : Divided M 1 X :=
  ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ _ => h.sub (filter_subset _ _)⟩

theorem Layer.sub (h : Layer M z Y) (p : N ⊆ M) : Layer N z Y := by
  intro E B P a v c
  exact h (fun e he => (a e he).trans (image_mono _
    (show occurrences N e ⊆ occurrences M e from filter_subset_filter _ p)))
    (fun x => (v x).trans (image_mono z p)) c

theorem Divided.stage (px : 1 ≤ X) (h : Layer M z Y)
    (a' : ∀ j ∈ M.image z, Divided (piece M z j) a X) :
    Divided M a (X*(Y+1)) := by
  choose! g cost good using a'
  let c := fun i => g (z i) i
  have bound (i) (m : i ∈ M) : c i < a :=
    cost _ (mem_image_of_mem z m) i (mem_filter.mpr ⟨m,rfl⟩)
  refine ⟨c,bound,fun j _ => join px (h.sub (filter_subset _ _)) ?_⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨m,e⟩ := mem_filter.mp hi
  refine (good _ (mem_image_of_mem z m) j
    (mem_image.mpr ⟨i,mem_filter.mpr ⟨m,rfl⟩,e⟩)).sub ?_
  intro k hk
  obtain ⟨s,w⟩ := mem_filter.mp hk
  obtain ⟨n,l⟩ := mem_filter.mp s
  change g (z k) k = j at l
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨n,w⟩,w ▸ l⟩

theorem occupied (z : Finset α → κ)
    (s : ∀ i ∈ M, Divided (fiber M z i) a X) :
    ∀ j ∈ M.image z, Divided (piece M z j) a X := by
  intro j hj
  obtain ⟨i,m,rfl⟩ := mem_image.mp hj
  exact (s i m).sub (fun _ h => mem_fiber.mpr (mem_filter.mp h))

section
variable [DecidableEq β] {f : Finset α → β}

omit [Fintype α] [LinearOrder α] in
theorem number (size : (M.image f).card ≤ b) :
    ∃ z : Finset α → ℕ, (∀ i ∈ M, z i < b) ∧
      ∀ i ∈ M, ∀ j ∈ M, z j = z i → f j = f i := by
  let L := M.image f
  let z := fun i => if h : i ∈ M then (L.equivFin ⟨f i,mem_image_of_mem f h⟩).val else 0
  refine ⟨z,fun i hi => ?_,fun i hi j hj e => ?_⟩
  · rw [show z i = _ from dif_pos hi]
    exact lt_of_lt_of_le (Fin.isLt _) size
  · unfold z at e
    rw [dif_pos hj,dif_pos hi] at e
    exact congrArg Subtype.val (L.equivFin.injective (Fin.ext e))

theorem Divided.split (size : (M.image f).card ≤ b)
    (s : ∀ i ∈ M, Divided (fiber M f i) a X) :
    Divided M (b*a) X := by
  obtain ⟨z,g,e⟩ := number size
  choose! w cost good using s
  let L := M.image f
  have pick (x) (hx : x ∈ L) : ∃ i ∈ M, f i = x := mem_image.mp hx
  choose! pick mp eq using pick
  let u := fun i => pick (f i)
  have inside (i) (hi : i ∈ M) : i ∈ fiber M f (u i) :=
    mem_fiber.mpr ⟨hi,(eq _ (mem_image_of_mem f hi)).symm⟩
  have wc (i) (hi : i ∈ M) : w (u i) i < a :=
    cost _ (mp _ (mem_image_of_mem f hi)) i (inside i hi)
  let c := fun i => z i*a + w (u i) i
  have bnd (i) (hi : i ∈ M) : c i < b*a := calc
    _ < z i*a+a := Nat.add_lt_add_left (wc i hi) _
    _ = _ := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (g _ hi)
  refine ⟨c,bnd,fun j hj => ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  refine (good _ (mp _ (mem_image_of_mem f hi)) _ (mem_image_of_mem _ (inside _ hi))).sub ?_
  intro t ht
  obtain ⟨m,h⟩ := mem_filter.mp ht
  have d : z t = z i := by
    rcases lt_trichotomy (z t) (z i) with a'|x|a'
    · have l := Nat.mul_le_mul_right a a'
      rw [Nat.succ_mul] at l
      unfold c at h
      have := wc _ m
      omega
    · exact x
    · have l := Nat.mul_le_mul_right a a'
      rw [Nat.succ_mul] at l
      unfold c at h
      have := wc _ hi
      omega
  have same : u t = u i := congrArg pick (e i hi t m d)
  unfold c at h
  rw [d,same] at h
  have sub := inside _ m
  rw [same] at sub
  exact mem_filter.mpr ⟨sub,Nat.add_left_cancel h⟩

end

end
end Voronoi.Orders
