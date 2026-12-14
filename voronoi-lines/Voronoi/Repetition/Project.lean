import Voronoi.Repetition.Block
import Voronoi.Repetition.Witness

/-!
# Charging each successful depth block only once
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {V : Finset ι}

theorem projected_bands (c : r * span k ≤ z.length) :
    bands (byBlock (path T S h a z) (span k)) r ⊆
      bands (byBlock (history T S 1 (up z (r*span k))) (span k)) r := by
  intro t m
  obtain ⟨j,u,l,e⟩ := mem_bands.mp m
  obtain ⟨s,w,rfl⟩ := mem_image.mp u
  have x := (Nat.div_lt_iff_lt_mul (span_pos k)).mp l
  exact mem_bands.mpr ⟨_,mem_image_of_mem _ (path_split w x c),l,e⟩

theorem row_flag (endp : z ∈ endsAt T S h) (x : Separated S U) (s : U ⊆ T)
    (l : i ∈ path T S h a z) (u : j ∈ path T S h a z) (lt : i < j)
    (c : row k i = r) (d : row k j = r) :
    up z (r*span k) ∈ flags T U h k := by
  obtain ⟨t,p,q,g⟩ := path_fork endp x s l u lt
  exact flags_mem (mem_end.mp endp).1.le g (q.trans_lt (mem_path.mp u).1)
    (row_between c d p q)

theorem row_earlier (q : 0 < b) (p : r ∈ goodRows (path T S h a z) b k) :
    ∃ i ∈ path T S h a z, i < r*span k := by
  obtain ⟨t,m⟩ := card_pos.mp (q.trans_le (mem_filter.mp p).2.2)
  obtain ⟨j,u,l,_⟩ := mem_bands.mp m
  obtain ⟨i,f,rfl⟩ := mem_image.mp u
  exact ⟨i,f,(Nat.div_lt_iff_lt_mul (span_pos k)).mp l⟩

theorem row_charge (q : 0 < b) (endp : z ∈ endsAt T S h)
    (x : Separated S U) (s : U ⊆ T) (y : Separated S V) (t : V ⊆ T)
    (m : r ∈ goodRows (path T S h a z) b k) :
    let v := up z (r*span k)
    v ∈ tree h [] ∧ admitted T S U V b h k v ∧
      row k v.length = r ∧ owner T S h v = z := by
  obtain ⟨_,g,f⟩ := mem_filter.mp m
  obtain ⟨i,l,j,u,c,d,lt⟩ := row_pair g
  have cz := (row_low c).trans_lt (mem_path.mp l).1
  have zh := (mem_end.mp endp).1
  have e := up_level cz.le
  obtain ⟨p,hp,w⟩ := row_earlier q m
  refine ⟨mem_root.mpr (by rw [e]; omega),?_,by rw [e,row_round],path_owner endp hp w.le cz.le⟩
  have fx := row_flag endp x s l u lt c d
  have fy := row_flag endp y t l u lt c d
  dsimp only [admitted,blockList]
  rw [if_pos fx,if_pos fy,e,row_round]
  have z : r ≤ h := (row_round k r).symm.le.trans
    ((row_bound k (r*span k)).trans (cz.le.trans zh.le))
  exact pass_windows z (span_pos k) (f.trans (card_le_card (projected_bands cz.le)))

theorem charge_rows (q : 0 < b) (x : Separated S U) (s : U ⊆ T)
    (y : Separated S V) (t : V ⊆ T) (k h : ℕ) (a : Bool) :
    ∑ z ∈ endsAt T S h, (goodRows (path T S h a z) b k).card ≤
      tally h [] (admitted T S U V b h k) := by
  rw [← card_sigma]
  let f := fun w : Σ _ : List Bool, ℕ => up w.1 (w.2*span k)
  apply card_le_card_of_injOn f
  · intro w m
    obtain ⟨endp,g⟩ := mem_sigma.mp m
    obtain ⟨u,v,_⟩ := row_charge q endp x s y t g
    exact mem_filter.mpr ⟨u,v⟩
  · rintro ⟨z,i⟩ mi ⟨w,j⟩ mj e
    obtain ⟨a₁,t₁⟩ := mem_sigma.mp mi
    obtain ⟨a₂,t₂⟩ := mem_sigma.mp mj
    obtain ⟨_,_,u,l⟩ := row_charge q a₁ x s y t t₁
    obtain ⟨_,_,v,r⟩ := row_charge q a₂ x s y t t₂
    dsimp only [f] at e u l v r
    rw [e] at u l
    have h₁ := l.symm.trans r
    have h₂ := u.symm.trans v
    cases h₁
    cases h₂
    rfl

end
end Voronoi.Repetition
