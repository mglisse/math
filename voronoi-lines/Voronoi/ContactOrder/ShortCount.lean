import Voronoi.ContactOrder.Branches

/-!
# Counting edges inside a cluster
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Short NearFoot.Cheap
variable {O N : R3}

def projectedPairs (H : Finset (Edge S)) (x y : S.label) := (x,y) ∈ H.image labels

theorem projected_mem (p : projectedPairs H x y) :
    ∃ e ∈ H, e.1.1 = x ∧ e.2.1 = y := by
  obtain ⟨e,m,l⟩ := mem_image.mp p
  exact ⟨e,m,congrArg Prod.fst l,congrArg Prod.snd l⟩

theorem counted (d : Copies H L) (s : Sparse univ (projectedPairs H) (levels S.n) C) :
    Cheap H (L*Orders.density C) :=
  projected d (Orders.cheap s S.rank_size (by
    rintro ⟨x,y⟩ h
    unfold projectedPairs
    simpa only [mem_image] using h))

def need (M : Motion χ) (Z : Angles χ) := 2*span (Z.atQ 0) (M.test 0)+1
def fee (M : Motion χ) (Z : Angles χ) (b L h : ℕ) :=
  L * Orders.density (2^b * (Z.labels h + M.price (span (Z.atQ 0) (M.test 0)+1) h))

theorem fee_slow (M : Motion χ) (Z : Angles χ) (b L : ℕ) : Slow (fee M Z b L) :=
  (Slow.const L).mul (Short.small_cost M Z b).density

theorem Cluster.count_in (M : Motion χ) (Z : Angles χ) (c : Cluster P H O N Z.δ)
    (u : P.Valid H L) (gap : 24*Z.K ≤ K/16) (large : 25*100 ≤ Z.δ*(K/16))
    (many : need M Z ≤ b) (split : ∀ k, P.A.hi k ≤ Z.δ/100 ∨ 16 ≤ P.A.lo k) :
    Cheap H (fee M Z b L (levels S.n)) := by
  let T := relocate S O
  let q := levels S.n
  let p := Z.atQ q
  let test := M.test q
  let A := widen P.A
  have enough : Fintype.card Bool * span p test < b := many
  refine counted u.copies (Sparse.steps (NearFoot.Cheap.Flag T N p.δ A) enough ?_ ?_)
  · intro x y g k
    obtain ⟨e,m,rfl,rfl⟩ := projected_mem g
    exact c.flag u m k (split k)
  intro w g
  cases w with
  | false =>
    refine (lifted_with (S:=T) test (by norm_num) p.pos p.small large (b:=span p test+1)
      (by unfold span; omega) g g.strictMono (N:=N) (A:=A) (F:=_)
      (fun _ _ h => h.2)).grow ?_
    exact Nat.le_add_left _ _
  | true =>
    have le : p.b ≤ span p test+1 := by unfold span; omega
    let j (k : Fin p.b) := g (k.castLE le)
    have ord : StrictMono j := fun _ _ h => g.strictMono h
    refine (polar p (Z.bound q T) c.unit gap j ord (A:=A) (F:=_)
      (fun _ _ h k => h.2 (k.castLE le))).grow ?_
    exact Nat.le_add_right _ _

def first (h : m+n ≤ b) : Fin m ↪o Fin b :=
  OrderEmbedding.ofStrictMono (fun k : Fin m => (⟨k.val,by omega⟩ : Fin b))
    (fun _ _ l => l)

def last (h : m+n ≤ b) : Fin n ↪o Fin b :=
  OrderEmbedding.ofStrictMono (fun k : Fin n => (⟨m+k.val,by omega⟩ : Fin b))
    (fun _ _ l => Nat.add_lt_add_left l _)

theorem prior (h : m+n ≤ b) (i j) : first h i < last h j := by
  change i.val < m+j.val
  omega

theorem Cluster.pick (c : Cluster P H O N δ) (f : Fin m ↪o Fin b) :
    Cluster (P.pick f) H O N δ :=
  ⟨c.unit,c.pos,c.small,fun _ v k => c.close _ v (f k),
    fun _ v k => c.aim _ v (f k),fun _ v k => c.chord _ v (f k)⟩

theorem Cluster.count (M : Motion χ) (Z : Angles χ) (c : Cluster P H O N Z.δ)
    (u : P.Valid H L) (gap : 24*Z.K ≤ K/16) (large : 25*100 ≤ Z.δ*(K/16))
    (many : need M Z+need M Z ≤ b) :
    Cheap H (fee M Z (need M Z) L (levels S.n)) := by
  by_cases small : ∀ i, P.A.hi (first many i) ≤ Z.δ/100
  · exact (c.pick _).count_in M Z (u.pick (first many)) gap large le_rfl
      (fun k => .inl (small k))
  push Not at small
  obtain ⟨i,p⟩ := small
  refine (c.pick _).count_in M Z (u.pick (last many)) gap large le_rfl (fun k => .inr ?_)
  have g : 0 < K := by linarith only [gap,Z.large]
  change 16 ≤ P.A.lo (last many k)
  linarith only [P.A.gaps (prior many i k),large,mul_lt_mul_of_pos_left p g]

end
end Voronoi.ContactOrder
