import Voronoi.Endpoint.Witness

/-!
# Break a common list of split levels into blocks with separated scales
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
open Exponent.Count
variable [Nonempty ι] {G₀ : ℝ} {M : Finset ℕ}

namespace Grid

variable (g : Grid p)

variable [Fintype ι]

theorem groups (k : 1 ≤ K) (cmp : Comparable p A K) (o : 1 ≤ G₀)
    (pack : Packing E (8*(K*G₀)+2) D)
    (ne : H.Nonempty) (x : Fin (required D b) → H → ℕ)
    (m : ∀ i z, g.mark A z.val (x i z))
    (ord : ∀ i j, i < j → ∀ e f, x i e < x j f) :
    ∃ R : Annuli b G₀, ∀ z ∈ H, Witnessed (b := b) p A R z := by
  let f (z : H) (i : ℕ) := if h : i < required D b then x ⟨i,h⟩ z else 0
  have full (z : H) (i) (l : i < required D b) : g.mark A z.val (f z i) := by
    rw [show f z i = x ⟨i,l⟩ z from dif_pos l]
    exact m _ _
  have lt (i j) (l : i < j) (r : j < required D b) (z w : H) : f z i < f w j := by
    unfold f
    rw [dif_pos (l.trans r),dif_pos r]
    exact ord _ _ (Fin.mk_lt_mk.mpr l) z w
  haveI : Nonempty H := ne.to_subtype
  let cap (i) := univ.sup (fun z => f z i)
  have ub (z : H) (i) : f z i ≤ cap i :=
    Finset.le_sup (f := fun z => f z i) (mem_univ _)
  have gap (i j) (l : i < j) (r : j < required D b) (z : H) : cap i < f z j := by
    obtain ⟨w,_,e⟩ := exists_mem_eq_sup _ (univ_nonempty (α := H)) (fun w => f w i)
    exact e.trans_lt (lt i j l r w z)
  have grow (i j) (l : i ≤ j) (r : j < required D b) : cap i ≤ cap j := by
    rcases l.eq_or_lt with rfl|u
    · exact le_rfl
    let z : H := Classical.arbitrary H
    exact (gap _ _ u r z).le.trans (ub z _)
  let a (j) := 4*g.rad (cap j)
  have mono (i j) (l : i ≤ j) (r : j < required D b) : a i ≤ a j :=
    mul_le_mul_of_nonneg_left (g.grow (grow _ _ l r)) (by norm_num)
  let n := enough D
  have bound (j : Fin b) : (j.val+1)*n < required D b :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_right _ j.isLt)
  have pos : 0 < required D b := Nat.succ_pos _
  have core (z : H) : ∃ i ∈ A (labels z.val), g.track z.val (cap 0) i := by
    obtain ⟨_,i,h,_,_,d,_⟩ := full z _ pos
    exact ⟨i,h,g.tracks d (ub z _)⟩
  have hits (z : H) (j : Fin b) : ∃ i ∈ A (labels z.val),
      ∀ o, lengthAt p z.val i o ∈ Set.Icc (G₀*a (j.val*n)) (a ((j.val+1)*n)) := by
    let r := j.val*n
    let t := (j.val+1)*n
    have e : t = r+n := Nat.succ_mul _ _
    have sr : r ≤ t := by omega
    have sm : t < required D b := bound j
    let U := Ioc r t
    obtain ⟨i,h,y⟩ := core z
    refine g.witness k cmp o pack h (g.tracks y (grow 0 r (Nat.zero_le _) (sr.trans_lt sm)))
      (M := U.image (f z)) ?_ ?_
    · have inj : Set.InjOn (f z) (↑U : Set ℕ) := by
        apply StrictMonoOn.injOn
        exact fun _ _ _ l d => lt _ _ d ((mem_Ioc.mp l).2.trans_lt sm) _ _
      rw [card_image_of_injOn inj,show U = Ioc r t from rfl,Nat.card_Ioc,e,Nat.add_sub_cancel_left]
      exact Nat.lt_succ_self _
    · intro v hv
      obtain ⟨l,d,rfl⟩ := mem_image.mp hv
      obtain ⟨s,a1⟩ := mem_Ioc.mp d
      have sl := a1.trans_lt sm
      exact ⟨gap r l s sl z,(ub _ _).trans (grow _ _ a1 sm),full _ _ sl⟩
  have valid (j : Fin b) : G₀*a (j.val*n) ≤ a ((j.val+1)*n) := by
    obtain ⟨_,_,u⟩ := hits (Classical.arbitrary H) j
    exact (u false).1.trans (u false).2
  have mul {x y : ℕ} (h : x ≤ y) (r : y < required D b) : G₀*a x ≤ G₀*a y :=
    mul_le_mul_of_nonneg_left (mono x y h r) (by linarith)
  have start (j : Fin b) : j.val*n < required D b :=
    (Nat.mul_le_mul_right n j.isLt.le).trans_lt (Nat.lt_succ_self _)
  have a0 (i) : 0 < a i := mul_pos (by norm_num) (g.pos _)
  let R : Annuli b G₀ :=
    ⟨a 0,fun j => G₀*a (j.val*n),fun j => a ((j.val+1)*n),a0 _,fun _ =>
      mul_pos (by linarith) (a0 _),valid,fun j => mul (Nat.zero_le _) (start j),
      fun _ j ij => mul (Nat.mul_le_mul_right n ij) (start j)⟩
  refine ⟨R,fun z hz => ?_⟩
  obtain ⟨i,h,y⟩ := core ⟨z,hz⟩
  exact ⟨⟨i,h,g.close y⟩,hits ⟨z,hz⟩⟩

end Grid

end
end Voronoi.Endpoint
