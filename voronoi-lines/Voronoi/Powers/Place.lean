import Voronoi.Powers.Select
import Voronoi.Powers.Node

/-!
# Counting marked sets along the two traversals
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}
open TwoScales Stations
variable {w : Node f → ℕ} {I : Finset (S.label × S.label)} {D₀ : ℕ}
variable {B₀ : Stations.Data S.label} {g : ℕ → ℕ}
variable {u₀ : ℕ → ℕ}

/-- The remaining work is local. Supply a valid plan, a path through
its observations and at most l colors on each pair at each node. -/
def Cover (S : Sample R3 χ) (t : Finset S.label → ℝ) (l : ℕ) :=
  ∃ D₁ L₁, Plan S D₁ L₁ t ∧
    ∃ (X₀ : Finset R3) (f : SpatialTree.Levels X₀) (p q : ↥S.M → Node f), ∃ z,
      (∀ i, Scan S D₁ L₁ i.val (p i) (q i)) ∧ Subsets.Assigned S test z ∧
      Branches.Overlap (fun i : ↥S.M => i.val) p q (tag S z) l

theorem Bounds.cover (h : Bounds S m b₀') (p : Measurements S a t) :
    Cover S t (shades m) := by
  obtain ⟨X₀,f,p₁,q₁,s⟩ := tree S m b₀'
  obtain ⟨b,e⟩ := colors h
  exact ⟨_,_,h.plan p,X₀,f,p₁,q₁,b,fun i => (s i).scan,e.valid,overlap h p s e⟩

/-- The subproblem at the marked nodes can use an arbitrary table of
pairs, including choices that depend on the requested records. -/
def Carry (S : Sample R3 χ) (t : Finset S.label → ℝ) (l : ℕ) :=
  ∃ D₁ L₁, Plan S D₁ L₁ t ∧
    ∃ (X₀ : Finset R3) (f : SpatialTree.Levels X₀) (p q : ↥S.M → Node f),
      (∀ i, Scan S D₁ L₁ i.val (p i) (q i)) ∧
      Branches.Inner (fun i : ↥S.M => i.val) p q l

theorem inner_placed (V : Motion χ) (p : Rising.Units P c ε η J 1)
    (G : Paths.Group S c J a t) (b : Carry S t l₀)
    (test : AngleTest (χ:=χ) c n g) (large : 201 ≤ R) (step : 20100 < ε/100000*R)
    (pack : Spatial.Packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2) D₀)
    (size : Anchors.amount 0 D₀ (words V (Powers.rows V n)+1) ≤ n₀)
    (treePack : Spatial.Packing (R3 × ℝ) 32 k₀) :
    S.M.card ≤ (support S.M).card * Branches.toll n₀ (levels S.n)
      (expense V n g (levels S.n)) (k₀*2) l₀ := by
  obtain ⟨D₁,L₁,u,X₀,f,p₁,q₁,s,h⟩ := b
  obtain ⟨B,h₀⟩ := prepare p G u
  obtain ⟨w,z,walk⟩ := Node.walks f
  have sm : Fintype.card ↥S.M ≤ 2^(levels S.n) := by
    rw [Fintype.card_coe]
    exact S.size.trans (levels_large _).le
  have eq : (univ : Finset ↥S.M).image (fun i => i.val) = S.M := by
    ext x
    simp
  have out {w : Node f → ℕ} (o : Branches.Traversal w) :
      Branches.Steps (fun i : ↥S.M => i.val) p₁ q₁ w n₀ (expense V n g (levels S.n)) :=
    steps V o s h₀ test large step pack size
  have q := Branches.count (Node.tree treePack) walk (fun i => (s i).low)
    (fun i => S.s.size _ i.property) (by omega) (by have := S.small; omega)
    sm (out walk.left) (out walk.right) h
  rw [eq] at q
  exact q

theorem Cover.carry (b : Cover S t l₀) (h : Subsets.Bill χ Powers.test u₀) :
    Carry S t (l₀*(u₀ (levels S.n)+1)) := by
  obtain ⟨D₁,L₁,u,X₀,f,p₁,q₁,z,s,e,cap⟩ := b
  obtain ⟨k,d⟩ := Spatial.packing (R3 × ℝ) 32
  exact ⟨D₁,L₁,u,X₀,f,p₁,q₁,s,Branches.inner (Node.tree d)
    (inside (Subsets.projects h e)) cap (fun i => (s i).low)⟩

/-- The two passes (and later the annular test) can use any fixed
iteration depth, with the same graph tests. -/
theorem cost_at {j₀ : ℕ} (V : Motion χ) (pv : ∀ b, Agreement.Bound j₀ (V.price b))
    (n : ℕ) (s : Agreement.Bound j₀ g) :
    Agreement.Bound j₀ (Powers.cost V n g) := by
  have a : Agreement.Bound j₀ (Powers.fee n g) :=
    Stations.loss_at _ ((Agreement.Bound.const _).mul ((Agreement.Bound.const _).add s))
  exact (OneBand.density (pv _)).add ((OneBand.density a).mul (.const _))

theorem expense_at {j₀ : ℕ} (V : Motion χ) (pv : ∀ b, Agreement.Bound j₀ (V.price b))
    (n m : ℕ) (s : Agreement.Bound j₀ g) :
    Agreement.Bound j₀ (TwoScales.cost V m (Powers.cost V n g)) :=
  ((OneBand.density (pv _)).add (cost_at V pv n s)).mul (.const _)

theorem by_paths_at {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ (S : Sample R3 χ) a t l, Paths.Group S c J a t → Carry S t l →
      S.M.card ≤ (support S.M).card * ((l+1)*f (levels S.n)) := by
  obtain ⟨n,g,h,test⟩ := Synchrony.local_test_at P pz p.pos p.low
  let R := max 201 (20200/(ε/100000))
  have large : 201 ≤ R := le_max_left ..
  have step : 20100 < ε/100000*R := by
    have pe := p.pe
    have s := (div_le_iff₀' (by positivity : 0 < ε/100000)).mp (le_max_right 201 _ :
      20200/(ε/100000) ≤ R)
    exact lt_of_lt_of_le (by norm_num : (20100:ℝ) < 20200) s
  obtain ⟨D,r⟩ := Spatial.packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2)
  obtain ⟨k,s⟩ := Spatial.packing (R3 × ℝ) 32
  let l := Anchors.amount 0 D (words V (Powers.rows V (n+1))+1)
  have pay := Branches.toll_at l (k*2) (expense_at V pv (n+1) (Powers.rows V (n+1)) h)
    (Agreement.Bound.const 1)
  refine ⟨_,pay,?_⟩
  intro S a t b G d
  have x := inner_placed V p G d test large step r (le_refl l) s
  exact x.trans (Nat.mul_le_mul_left _ (by simpa only [mul_one] using
    (Branches.linear (m:=l) (h:=levels S.n) (D:=expense V (n+1) g (levels S.n))
      (F:=k*2) (K:=1) (L:=b))))

theorem by_paths (V : Motion χ) (p : Rising.Units P c ε η J 1) :
    ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3 χ) a t l, Paths.Group S c J a t → Carry S t l →
      S.M.card ≤ (support S.M).card * ((l+1)*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := by_paths_at V (fun b => (V.slow b).iterated) P.slow.iterated p
  exact ⟨f,s.small,y⟩

theorem by_cover_at {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ (S : Sample R3 χ) a t l, Paths.Group S c J a t → Cover S t l →
      S.M.card ≤ (support S.M).card * ((l+1)*f (levels S.n)) := by
  obtain ⟨f,s,d⟩ := by_paths_at V pv pz p
  obtain ⟨u,v,b⟩ := Subsets.bills_at (χ:=χ) (P:=Powers.test) keep (valid_at (χ:=χ) j₀)
  refine ⟨_,(v.add (Agreement.Bound.const 1)).mul s,?_⟩
  intro S a t l G h
  refine (d S a t _ G (h.carry b)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

theorem by_cover (V : Motion χ) (p : Rising.Units P c ε η J 1) :
    ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3 χ) a t l, Paths.Group S c J a t → Cover S t l →
      S.M.card ≤ (support S.M).card * ((l+1)*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := by_cover_at V (fun b => (V.slow b).iterated) P.slow.iterated p
  exact ⟨f,s.small,y⟩

theorem framed_at {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ (S : Sample R3 χ) m, Flight.Framed (Law m) c J S →
      S.M.card ≤ (support S.M).card * ((m+1)*f (levels S.n)) := by
  obtain ⟨f,s,d⟩ := by_cover_at V pv pz p
  refine ⟨_,(Agreement.Bound.const 2000).mul s,?_⟩
  rintro S m ⟨⟨a₀,h⟩,a,t,U,G,_⟩
  refine (d S a t _ G (h.cover G.toMeasurements)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold shades; omega)

theorem framed (V : Motion χ) (p : Rising.Units P c ε η J 1) :
    ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3 χ) m, Flight.Framed (Law m) c J S →
      S.M.card ≤ (support S.M).card * ((m+1)*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := framed_at V (fun b => (V.slow b).iterated) P.slow.iterated p
  exact ⟨f,s.small,y⟩

end
end Voronoi.Powers
