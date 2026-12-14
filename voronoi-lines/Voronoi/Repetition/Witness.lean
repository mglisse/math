import Voronoi.Repetition.Peels

/-!
# Two peels on the same side force an event branch
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

theorem follow (endp : z ∈ endsAt T S h) (m : i ∈ path T S h a z) :
    up z (i+1) = (!a) :: up z i := by
  obtain ⟨l,g,_⟩ := mem_path.mp m
  have x := (mem_end.mp endp).2.1.trans (pop_mono T S (up_le z (i+1)))
  obtain ⟨c,r⟩ := up_step l
  have e : c ≠ a := by
    rintro rfl
    rw [r,g.1] at x
    omega
  cases a <;> cases c <;> simp_all only [Bool.not_true,Bool.not_false]

theorem path_split (m : i ∈ path T S h a z) (u : i < j) (l : j ≤ z.length) :
    i ∈ history T S 1 (up z j) := by
  rw [mem_history,up_level l,← up_coherent (up_le z j) (by rw [up_level l]; omega : i ≤ (up z j).length)]
  exact ⟨u,(mem_path.mp m).2.1.split⟩

/-- An event after the first peel and before the next one has already
left the path by the time the second singleton has been removed. -/
theorem off_path (endp : z ∈ endsAt T S h) (x : Separated S U) (s : U ⊆ T)
    (l : i ∈ path T S h a z) (r : j ∈ path T S h a z) (lt : i < j) :
    ∃ t ∈ U, t ∈ cell T (up z i) ∧ t ∉ cell T (up z (j+1)) := by
  have gj := (mem_path.mp r).2.1
  have gi := (mem_path.mp l).2.1
  obtain ⟨u,mu,pu⟩ := pop_pos.mp (gi.split a)
  obtain ⟨v,mv,pv⟩ := pop_pos.mp (gj.split a)
  have m := cell_sub T (List.suffix_cons ..) pu
  have n := cell_sub T (up_mono lt (mem_path.mp r).1.le) (cell_sub T (List.suffix_cons ..) pv)
  have w := cell_sub T (up_mono (Nat.le_succ i) (mem_path.mp l).1) n
  rw [follow endp l] at n
  rw [follow endp r]
  cases a
  · obtain ⟨t,mt,e,f⟩ := x _ mu _ mv (cell_lt pu n)
    exact ⟨t,mt,cell_between m w (s mt) e f,fun p => (cell_lt pv p).not_ge f⟩
  · obtain ⟨t,mt,e,f⟩ := x _ mv _ mu (cell_lt n pu)
    exact ⟨t,mt,cell_between w m (s mt) e f,fun p => (cell_lt p pv).not_ge e⟩

theorem event_fork {u : ι} (l : j < z.length) (p : u ∈ U)
    (i₀ : u ∈ cell T (up z i)) (j₀ : u ∉ cell T (up z (j+1)))
    (d : i ≤ j) (m : 0 < pop T U (up z (j+1))) :
    ∃ t, i ≤ t ∧ t ≤ j ∧ Fork T U 1 (up z t) := by
  let G := (range (j+1)).filter (fun t => u ∈ cell T (up z t))
  have g : i ∈ G := mem_filter.mpr ⟨mem_range.mpr (by omega),i₀⟩
  let t := G.max' ⟨i,g⟩
  have e : i ≤ t := le_max' G i g
  have lt : t < j+1 := mem_range.mp (mem_filter.mp (max'_mem G ⟨i,g⟩)).1
  have a : u ∈ cell T (up z t) := (mem_filter.mp (max'_mem G ⟨i,g⟩)).2
  have b : u ∉ cell T (up z (t+1)) := by
    intro b
    by_cases q : t = j
    · exact j₀ (q ▸ b)
    have f : t+1 ∈ G := mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩
    exact (Nat.lt_succ_self t).not_ge (le_max' G _ f)
  have down := up_mono (v:=z) (show t+1 ≤ j+1 by omega) l
  have y := m.trans_le (pop_mono T U down)
  have q : pop T U (up z (t+1)) < pop T U (up z t) :=
    card_lt_card ((ssubset_iff_of_subset (inter_subset_inter
      (cell_sub T (up_mono (Nat.le_succ t) (show t < z.length by omega))) Subset.rfl)).mpr
      ⟨u,mem_inter.mpr ⟨a,p⟩,fun w => b (mem_inter.mp w).1⟩)
  obtain ⟨c,f⟩ := up_step (show t < z.length by omega)
  rw [f] at y q
  refine ⟨t,e,by omega,fork_iff.mpr ?_⟩
  rw [pop_add T U (up z t)] at q
  cases c <;> omega

theorem path_fork (endp : z ∈ endsAt T S h) (x : Separated S U) (s : U ⊆ T)
    (l : i ∈ path T S h a z) (r : j ∈ path T S h a z) (lt : i < j) :
    ∃ t, i ≤ t ∧ t ≤ j ∧ Fork T U 1 (up z t) := by
  obtain ⟨u,p,c,d⟩ := off_path endp x s l r lt
  apply event_fork (mem_path.mp r).1 p c d lt.le
  exact pop_event x s ((mem_end.mp endp).2.1.trans (pop_mono T S (up_le ..)))

end
end Voronoi.Repetition
