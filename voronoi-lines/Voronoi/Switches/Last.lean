import Voronoi.Switches.Height

/-!
# At the greatest height a fourth label must win
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

variable {K U : Set R3} {o : Order3 S} {Q : β → Prop}

theorem closed (L : β → Site R3) (S : Finset β) : IsClosed {p | Weak L S p} := by
  simp only [Weak,setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (score_cont _) (score_cont _)

variable [Fintype β]

/-- At every weak tie we are strictly inside the window and can move in height.
The predicate Q restricts the labels allowed to arrive at the triple. -/
def Clear (L : β → Site R3) (o : Order3 S) (K U : Set R3) (Q : β → Prop) :=
  ∀ p ∈ K, Weak L S p → p ∈ U ∧ area o L p ≠ 0 ∧
    ∀ k ∈ winners L p, k ∉ S → Q k

theorem Clear.near (h : Clear L o K U Q) (compact : IsCompact K) (op : IsOpen U) :
    ∀ᶠ B in 𝓝 L, Clear B o K U Q := by
  refine compact.eventually_forall_of_forall_eventually (x₀:=L)
    (P:=fun B p => Weak B S p → p ∈ U ∧ area o B p ≠ 0 ∧
      ∀ k ∈ winners B p, k ∉ S → Q k) ?_
  intro p hp
  by_cases w : Weak L S p
  · obtain ⟨mem,e,q⟩ := h p hp w
    have u : ∀ᶠ z : (β → Site R3) × R3 in 𝓝 (L,p), z.2 ∈ U :=
      continuousAt_snd (op.mem_nhds mem)
    have f : ∀ᶠ z : (β → Site R3) × R3 in 𝓝 (L,p), area o z.1 z.2 ≠ 0 :=
      (area_joint o).continuousAt.eventually_ne e
    filter_upwards [u,f,outside_joint (exact_winners L p)] with z hz nz stable hz'
    refine ⟨hz,nz,fun k hk d => q k ?_ d⟩
    by_contra v
    exact ((exact_winners z.1 z.2).win hk o.i).not_gt (stable o.i
      (w.subset (exact_winners L p) o.left) k v)
  · filter_upwards [no_tie_near w] with z h e
    exact (h e).elim

theorem last {h : ℝ} (g : Generic L) (safe : Clear L o K U Q)
    (compact : IsCompact K) (op : IsOpen U) (cap : ∀ p ∈ U, h ≤ p 2 → p ∈ K)
    (hit : ∃ p ∈ U, Exact L S p ∧ p 2 = h) :
    ∃ p ∈ U, h < p 2 ∧ ∃ k ∉ S, Q k ∧ Exact L (insert k S) p := by
  obtain ⟨y,hy,w,eq⟩ := hit
  have ne : (K ∩ {p | Weak L S p}).Nonempty := ⟨y,cap y hy eq.ge,w.weak⟩
  have c : Continuous (fun p : R3 => p 2) := by fun_prop
  obtain ⟨p,⟨hp,u⟩,max⟩ := (compact.inter_right (closed L S)).exists_isMaxOn ne c.continuousOn
  have start : h ≤ p 2 := eq.ge.trans (max (show y ∈ K ∩ {p | Weak L S p} from
    ⟨cap y hy eq.ge,w.weak⟩))
  obtain ⟨inside,e,q⟩ := safe p hp u
  have triple (x) (ex : Exact L S x) : Triple L S x :=
    ⟨by rw [o.list]; exact triple_card o.ij o.ik o.jk,ex.tied,
      fun _ _ _ _ d => g.skew.feet d _⟩
  have no (x) (hx : x ∈ U) (ex : Exact L S x) (ex' : area o L x ≠ 0)
      (z : x 2 = p 2) : False := by
    obtain ⟨a,ha,s,t⟩ := higher (triple x ex) ex' ex (op.mem_nhds hx)
    rw [z] at t
    exact t.not_ge (max (show a ∈ K ∩ {p | Weak L S p} from
      ⟨cap _ ha (start.trans t.le),s.weak⟩))
  have sub := Weak.subset u (exact_winners L p)
  have miss : ¬ winners L p ⊆ S := by
    intro f
    exact no p inside ((Finset.Subset.antisymm sub f).symm ▸ exact_winners L p) e rfl
  obtain ⟨k,hk,d⟩ := Finset.not_subset.mp miss
  have size : S.card = 3 := (triple y w).card
  have full : insert k S = winners L p := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hk sub) (by rw [Finset.card_insert_of_notMem d,size]; exact g.bound _ p (exact_winners _ _))
  refine ⟨p,inside,lt_of_le_of_ne start ?_,k,d,q _ hk d,full.symm ▸ exact_winners L p⟩
  intro t
  exact no y hy w (safe _ (cap y hy eq.ge) w.weak).2.1 (eq.trans t)

end
end Voronoi.Switches
