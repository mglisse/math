import Voronoi.Origins.Zones

/-!
# A common origin without paying for the ambient tree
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
open Repetition Heavy
variable [PartialOrder γ]

/-- Group first by light edges. The local estimate may use the
full short name and keep the coarse nodes on the long pairs. -/
theorem group (tree : Forest γ) (sz : I.card ≤ 2^h)
    (up : ∀ i ∈ I, r i ≤ p i) (lo : ∀ i ∈ I, p i ≤ s i)
    (last : ∀ J ⊆ I, ∀ o, Zone J p r o →
      J.card ≤ price J a (fun i => (r i,s i,k i)) p * m) :
    I.card ≤ price I a (fun i => (r i,s i,k i)) p * (overhead h * m) := by
  rcases I.eq_empty_or_nonempty with z|ne
  · rw [z,card_empty]; exact Nat.zero_le _
  obtain ⟨C,size,c,f⟩ := restrict_sites r p s sz ne
  have ord : Forest C := below tree
  have a₀ (i) (y : i ∈ I) : c (r i) ≤ c (p i) := by
    change (c (r i)).val ≤ (c (p i)).val
    rw [(f i y).1,(f i y).2.1]
    exact up i y
  have b₀ (i) (y : i ∈ I) : c (p i) ≤ c (s i) := by
    change (c (p i)).val ≤ (c (s i)).val
    rw [(f i y).2.1,(f i y).2.2]
    exact lo i y
  obtain ⟨x,g,t⟩ := Light.group ord size I (c ∘ p) (c ∘ r) (c ∘ s) a₀ b₀
  let y := x ∘ (c ∘ p)
  have short : Parts I a.short (fun i => (r i,s i,k i)) y (overhead h) := by
    intro J j same
    rcases J.eq_empty_or_nonempty with e|⟨i,u⟩
    · simp [e]
    have sub : J.image y ⊆ Light.choices ord (h+2) (c (r i)) (c (s i)) := by
      intro z m
      obtain ⟨v,l,rfl⟩ := mem_image.mp m
      obtain ⟨er,q⟩ := Prod.mk.inj (same i u v l).2
      obtain ⟨es,_⟩ := Prod.mk.inj q
      rw [er,es]
      exact t _ (j l)
    exact (card_le_card sub).trans (Light.choices_size ..)
  have know : Knows I p y := fun _ _ _ _ e => congrArg (x ∘ c) e
  have long (v) : Parts I (a.long v) p y (overhead h) :=
    (fixed know (a.long v)).mono (by unfold overhead; omega)
  apply distribute short long
  intro z _
  have small := cl_sub I y z
  exact last _ small _ ((whole x g z).map Subtype.val (fun _ _ l => l)
    (fun _ u => (f _ (small u)).2.1) (fun _ u => (f _ (small u)).1))

/-- The extra charge for grouping is small as a function of h. -/
def factor (h m : ℕ) := 3*(overhead h*m)

theorem factor_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => factor h (u h)) :=
  (Small.const 3).mul (overhead_small.mul a)

theorem finish (tree : Forest γ) (sz : I.card ≤ 2^h)
    (last : ∀ J ⊆ I, ∀ r s : ι → γ, (∀ i ∈ J, t i ≤ r i ∧ r i ≤ p i ∧ p i ≤ s i) →
      ∀ o, Zone J p r o → J.card ≤ price J a (fun i => (r i,s i,k i)) p * m) :
    Finish I a p t k (factor h m) := by
  intro J j L v
  obtain ⟨long,r,s,pos,short⟩ := v
  have z := group (a:=a) (k:=k) tree ((card_le_card j).trans sz)
    (fun _ l => (pos _ l).2.1) (fun _ l => (pos _ l).2.2)
    (fun U u => last _ (u.trans j) r s (fun _ b => pos _ (u b)))
  have b := Nat.add_le_add (Nat.add_le_add short (long false)) (long true)
  exact z.trans ((Nat.mul_le_mul_right _ b).trans_eq (by unfold factor; ring))

end
end Voronoi.Origins
