import Voronoi.Endpoint.Thin

/-!
# A repetition estimate for observables on sets of nodes
-/

namespace Voronoi.Endpoint

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ν : Type} {h b k n C D i j t r : ℕ}
variable {S T U V : Finset ν} {P Q : Finset ℕ}
variable {events : α → Finset ℕ} {f : ν → α × α} {d : ν → ℕ} {w : ν → β}
variable {e : α × α} {u v : ν}

variable [DecidableEq α]

def appear (S : Finset ν) (f : ν → α × α) (d : ν → ℕ) (e : α × α) :=
  (S.filter fun u => f u = e).image d

theorem mem_appear : i ∈ appear S f d e ↔ ∃ u ∈ S, f u = e ∧ d u = i := by
  simp only [appear,mem_image,mem_filter,and_assoc]

theorem selected.cost (l : selected V f d events) :
    mass (V.image f) (appear V f d) = V.card := by
  have p := sum_card_fiberwise_eq_card_filter V (V.image f) f
  rw [filter_true_of_mem (fun u m => mem_image_of_mem f m)] at p
  refine Eq.trans ?_ p
  refine sum_congr rfl fun e _ => card_image_of_injOn ?_
  intro u m v n q
  obtain ⟨mu,a⟩ := mem_filter.mp m
  obtain ⟨mv,c⟩ := mem_filter.mp n
  exact l _ mu _ mv (a.trans c.symm) false (.inl q)

theorem selected.both (l : selected V f d events) :
    Charged (V.image f) (appear V f d) events := by
  have s (e) (a : Bool) : Separated (appear V f d e) (events (side a e)) := by
    intro i mi j mj h
    obtain ⟨u,vu,r,rfl⟩ := mem_appear.mp mi
    obtain ⟨v,vv,q,rfl⟩ := mem_appear.mp mj
    by_contra! p
    have m := l _ vu _ vv (r.trans q.symm) a (.inr (by
      rw [r,min_eq_left h.le,max_eq_right h.le]
      exact fun _ b c m => (p _ b c).not_ge m))
    exact h.ne (congrArg _ m)
  exact fun e _ => ⟨s e false,s e true⟩

theorem count_image [Fintype α] [DecidableEq β] (p : fewInGap S f d events w n)
    (time : ∀ u ∈ S, d u ∈ P) (size : P.card ≤ 2^h) (inside : Valid events P)
    (bound : Limit (S.image f) (appear S f d) b D) :
    (S.image w).card ≤ (Short.price b h * (S.image f).card +
      Short.price b h * D * weight events) * (n+n) := by
  obtain ⟨V,l,a,c⟩ := thin p
  have s := image_mono f l
  have r : Limit (V.image f) (appear V f d) b D := bound.sub s
    (fun _ _ => image_mono d (filter_subset_filter _ l))
  have g : Inside (V.image f) (appear V f d) P := by
    intro e _ i m
    obtain ⟨u,x,_,rfl⟩ := mem_appear.mp m
    exact time u (l x)
  have z := Short.valid b h size g inside r a.both
  rw [a.cost] at z
  exact c.trans (Nat.mul_le_mul_right _ (z.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (card_le_card s)) _)))

end
end Voronoi.Endpoint
