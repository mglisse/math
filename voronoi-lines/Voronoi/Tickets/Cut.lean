import Voronoi.Tickets.Ends

/-!
# Cutting an interval when the name of its pair changes
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

variable [LinearOrder τ] {R : Book α τ}
variable {a : ι → ι} {d : ι → Bool} {s : ι → τ}

theorem flip_twice (d : Bool) (x : α × α) : flip d (flip d x) = x := by
  cases d <;> simp [flip]

def splitKey (e : ι → α × α) (d : ι → Bool) (p s : ι → τ) (a : ι → ι) (i : ι) :=
  (max (s i) (p (a i)),e i,d i)

theorem split_size (m : ∀ i ∈ I, (s i,flip (d i) (e i)) ∈ R.rows)
    (same : ∀ i ∈ I, e (a i) = e i) :
    (I.image (splitKey e d p s a)).card ≤ 2*(R.rows.card + (I.image a).card) := by
  let L := (R.rows ×ˢ (univ : Finset Bool)).image fun y => (y.1.1,flip y.2 y.1.2,y.2)
  let H := ((I.image a) ×ˢ (univ : Finset Bool)).image fun y => (p y.1,e y.1,y.2)
  have sizeL : L.card ≤ R.rows.card*2 := card_image_le.trans_eq (by simp)
  have sizeH : H.card ≤ (I.image a).card*2 := card_image_le.trans_eq (by simp)
  have sub : I.image (splitKey e d p s a) ⊆ L ∪ H := by
    intro x h
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    rcases le_total (p (a i)) (s i) with q|q
    · refine mem_union_left _ (mem_image.mpr
        ⟨((s i,flip (d i) (e i)),d i),mem_product.mpr ⟨m i u,mem_univ (d i)⟩,?_⟩)
      simp [splitKey,max_eq_left q,flip_twice]
    refine mem_union_right _ (mem_image.mpr
      ⟨(a i,d i),mem_product.mpr ⟨mem_image_of_mem a u,mem_univ (d i)⟩,?_⟩)
    simp [splitKey,max_eq_right q,same i u]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans ((Nat.add_le_add sizeL sizeH).trans_eq (by ring)))

/-- If two resulting intervals have the same adjusted start, they
serve a single run, even when the start is not an occupied time. -/
theorem one_name (runs : RunsOf I p e k)
    (lo : ∀ i ∈ I, a i ∈ I ∧ e (a i) = e i ∧ k (a i) = k i)
    (pos : ∀ i ∈ I, max (s i) (p (a i)) ≤ p i) :
    Knows I (splitKey e d p s a) k := by
  have f {i j} (u : i ∈ I) (v : j ∈ I)
      (z : splitKey e d p s a i = splitKey e d p s a j) (q : p i ≤ p j) : k i = k j := by
    obtain ⟨r,h⟩ := Prod.mk.inj z
    obtain ⟨eq,_⟩ := Prod.mk.inj h
    obtain ⟨m,w,b⟩ := lo j v
    exact (runs m v u w (eq.trans w.symm) b
      ((le_max_right _ _).trans (r.symm.trans_le (pos i u))) q).trans b
  intro i u j v z
  exact (le_total (p i) (p j)).elim (f u v z) (fun q => (f v u z.symm q).symm)

theorem cut (runs : RunsOf I p e k) (dir : ι → Bool)
    (read : ∀ i ∈ I, (s i,flip (dir i) (e i)) ∈ R.here (p i))
    (lim : R.degree D) :
    Nonempty (Ends I p e k (2*(R.rows.card + (I.image fun i => (e i,k i)).card)) D) := by
  obtain ⟨a,c,h⟩ := first I (fun i => (e i,k i)) p
  have lo (i) (m : i ∈ I) := Prod.mk.inj (h i m).2.1
  let f := splitKey e dir p s a
  let t (i) := max (s i) (p (a i))
  have pos (i) (m : i ∈ I) : t i ≤ p i :=
    max_le (((mem_filter.mp (read i m)).2).elim Eq.le And.left) (h i m).2.2
  have live (i) (m : i ∈ I) (q : t i < p i) (u) (l : t i ≤ u) (r : u ≤ p i) :
      (flip (dir i) (e i)).2 ∈ R.out u (flip (dir i) (e i)).1 := by
    have le : s i ≤ t i := le_max_left _ _
    rcases (mem_filter.mp (read i m)).2 with z|⟨_,z⟩
    · exact (q.not_ge ((show s i = p i from z).symm.trans_le le)).elim
    exact z u (le.trans l) r
  have sz : (I.image f).card ≤ 2*(R.rows.card + (I.image a).card) :=
    split_size (R:=R) (fun i m => (mem_filter.mp (read i m)).1) (fun i m => (lo i m).1)
  exact trim (f:=f) (u:=t) (dir:=dir) (out:=R.out) (sz.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left c.card _))) lim
    (fun _ _ _ _ q => (Prod.mk.inj (Prod.mk.inj q).2).1)
    (one_name runs (fun i m => ⟨(h i m).1,lo i m⟩) pos)
    (fun _ _ _ _ q => (Prod.mk.inj q).1)
    (fun _ _ _ _ q => (Prod.mk.inj (Prod.mk.inj q).2).2) pos live

end
end Voronoi.Tickets
