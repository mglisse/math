import Voronoi.Revisits.Finish

/-!
# Summing lists through a partition
-/

namespace Voronoi.Origins

open Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}

/-- The two long lists use the same nodes. The short list may
contain extra information such as a radius band or a chosen point. -/
def price (I : Finset ι) (a : Trio ι α) (k : ι → κ) (p : ι → γ) :=
  units I a.short k + units I (a.long false) p + units I (a.long true) p

theorem price_sub (j : J ⊆ I) (a : Trio ι α) (k : ι → κ) (p : ι → γ) :
    price J a k p ≤ price I a k p :=
  Nat.add_le_add (Nat.add_le_add (units_sub j _ _) (units_sub j _ _)) (units_sub j _ _)

theorem basic (I : Finset ι) (e : ι → α × α) (k : ι → κ) :
    (I.image e).card ≤ units I e k := measure fun _ _ _ _ h => (Prod.mk.inj h).1

theorem width_le (I : Finset ι) (a : Trio ι α) (k : ι → κ) (p : ι → γ) :
    a.width I ≤ price I a k p :=
  Nat.add_le_add (Nat.add_le_add (basic ..) (basic ..)) (basic ..)

theorem change (a : Trio ι α) (z : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
    a.short i = a.short j → k i = k j → f i = f j) (p : ι → γ) :
    price I a f p ≤ price I a k p :=
  Nat.add_le_add_right (Nat.add_le_add_right (reduce z) _) _

variable [DecidableEq ν]

/-- At most n parts meet any entry in a list. -/
def Parts (I : Finset ι) (e : ι → α × α) (k : ι → κ) (g : ι → ν) (n : ℕ) :=
  ∀ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, e i = e j ∧ k i = k j) → (J.image g).card ≤ n

theorem Parts.sub (v : Parts I e k g n) (s : J ⊆ I) : Parts J e k g n :=
  fun _ m => v _ (m.trans s)

theorem Parts.mono (v : Parts I e k g n) (l : n ≤ L) : Parts I e k g L :=
  fun _ m h => (v _ m h).trans l

theorem fixed (v : Knows I k g) (e : ι → α × α) : Parts I e k g 1 := by
  intro J j u
  apply card_le_one.mpr
  intro x r y s
  obtain ⟨i,m,rfl⟩ := mem_image.mp r
  obtain ⟨l,n,rfl⟩ := mem_image.mp s
  exact v (j m) (j n) (u _ m _ n).2

omit [DecidableEq ν] in
theorem cl_sub (I : Finset ι) (g : ι → ν) (x : ν) : cl I g x ⊆ I :=
  fun _ m => (mem_cl.mp m).1

theorem cl_total (I : Finset ι) (g : ι → ν) :
    I.card = ∑ x ∈ I.image g, (cl I g x).card := by
  rw [card_eq_sum_card_fiberwise (s:=I) (f:=g) (t:=I.image g) (fun _ m => mem_image_of_mem _ m)]
  refine sum_congr rfl fun x _ => congrArg card ?_
  ext i
  simp only [mem_cl,mem_filter]

theorem Parts.total (v : Parts I e k g n) :
    ∑ x ∈ I.image g, units (cl I g x) e k ≤ units I e k * n := by
  let f (i) := (e i,k i)
  have size : (I.image fun i => (f i,g i)).card ≤ (I.image f).card*n := by
    apply pair_bound
    intro x _
    exact v (cl I f x) (cl_sub ..) fun i m j y =>
      Prod.mk.inj ((mem_cl.mp m).2.trans (mem_cl.mp y).2.symm)
  have l : ∑ x ∈ I.image g, units (cl I g x) e k ≤
      ∑ x ∈ I.image g, ((cl I g x).image f).card :=
    sum_le_sum fun _ _ => store (fun _ _ _ _ h => h)
  rw [sum_classes] at l
  exact l.trans ((Knows.card (f:=fun i => (f i,g i)) (fun _ _ _ _ h =>
    congrArg Prod.swap h)).trans (size.trans (Nat.mul_le_mul_right _ (measure
      (fun _ _ _ _ h => h)))))

theorem distribute (x : Parts I a.short k g n)
    (y : ∀ c, Parts I (a.long c) p g n)
    (part : ∀ z ∈ I.image g, (cl I g z).card ≤ price (cl I g z) a k p * m) :
    I.card ≤ price I a k p * (n*m) := by
  rw [← mul_assoc,cl_total I g]
  refine (sum_le_sum part).trans ?_
  rw [← sum_mul]
  apply Nat.mul_le_mul_right
  unfold price
  rw [sum_add_distrib,sum_add_distrib,add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add x.total (y false).total) (y true).total

end
end Voronoi.Origins
