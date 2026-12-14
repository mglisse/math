import Voronoi.Exponent.SideCodes

/-!
# The six-edge test for two different size ranges

The same construction works for every sparsity parameter because
at most six edges need to be tested on a common slice.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

/-- Only one bounded test remains after grouping the right labels
by their costs. Its conclusion only uses the relative orders on
the edges of the original graph. -/
structure SliceTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q k : ℕ) (ρ ζ ω K : ℝ) (χ : Option ℕ) : Prop where
  pos : 0 < ρ
  tiny : ρ ≤ 1/1000000000000000
  pz : 0 < ζ
  small : 3000*ζ ≤ ρ
  half : ζ ≤ 1/2
  pw : 0 < ω
  large : 1 ≤ K
  apply : ∀ {S : Sample E χ} {N : E} {G : TestGraph S q} {u : Node S N}
    {o : Finset S.label} {κ α θ d : ℝ} {A : Annuli (k+1) κ} {g : Frame E}
    (a : Batch G u A d ρ ζ), Prepared S N α θ o → θ ≤ 1/100000 →
    K ≤ κ → g.N = N → (∀ l e, ‖u.ray (a.pick l e)-g.T‖ ≤ ω/16) →
    ∃ t : G.edge → ℝ, Comparisons.Consecutive G.edges t G.l ∧
      ∀ i j, 10000000*a.scale i ≤ a.scale j → Height.Split G.edges t G.m i j

variable {χ : Option ℕ} {k : ℕ}

theorem disparate {r M : ℕ} (seed : Frame E) (b : SliceTest E q k ρ ζ ω K χ)
    (tiny : θ ≤ 1/100000)
    {dir : E → Fin l} (period : 1/ρ ≤ (2:ℝ)^M)
    (near : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → dir X = dir Y → ‖X-Y‖ < ω/16)
    (many : Fintype.card (Fin l)*k < n) :
    Disparate E r n ((M+1)*Fintype.card (Fin l)^n) ρ θ ζ K χ := by
  refine ⟨?_⟩
  intro S N o u κ α A F c h price p le roles cover rule
  let R (t : Fin (M+1)) (x y) := F x y ∧ Dyadic.color M (u.cost y) = t
  rw [mul_assoc]
  refine Sparse.finite R (Fintype.card_fin _).le (fun _ _ g => ⟨_,g,rfl⟩) ?_
  intro t
  let P (v : Fin l) (k) (x y) :=
    ∃ i, S.Hit i x y ∧ u.radius i ∈ Icc (A.lo k) (A.hi k) ∧ dir (u.ray i) = v
  refine Sparse.steps P many ?_ ?_
  · intro x y g k
    obtain ⟨i,w,z⟩ := (cover g.1).1.1.more k
    exact ⟨_,i,w,z,rfl⟩
  intro v sel
  let W (x y : S.label) := R t x y ∧ ∀ k, P v (sel k) x y
  have cmp : Banded u W r price ρ :=
    fun T _ pd h => rule T pd fun _ _ g => ⟨(h g).1.1.1,(h g).2⟩
  refine two_bands b.pos (by linarith only [b.tiny]) period
    (fun _ _ _ _ g j => g.1.2.trans j.1.2.symm) (fun _ _ g => (cover g.1.1).2) cmp ?_
  refine six_edges (q:=q) (roles.sub (fun _ _ g => g.1.1)) ?_
  intro G y w eq
  obtain ⟨e,he⟩ := eq
  have cover ⦃x y⦄ (g : F x y) : Chain u A ζ x y := (cover g).1
  have starts (e) := (cover (w e).1.1.1).1.first
  choose start initial inside using starts
  have picks (k e) := (w e).1.2 k
  unfold P at picks
  choose pick hit dist tag' using picks
  let d := u.cost y
  have pd : 0 < d := u.cost_pos _
  have large := b.large.trans le
  have core : A.core = u.core := (cover (w e).1.1.1).1.core.symm
  have height (k) : A.hi k ≤ ζ*d := by
    change A.hi k ≤ ζ*u.cost y
    rw [← he]
    exact (cover (w e).1.1.1).2 k
  have first : u.core ≤ ζ*d := by
    let k : Fin n := ⟨0,Nat.zero_lt_of_lt many⟩
    rw [← core]
    exact (le_mul_of_one_le_left A.core_pos.le large).trans
      ((A.near k).trans ((A.valid k).trans (height k)))
  have left (i) : u.cost (G.i i) ≤ ρ*d := by
    obtain ⟨z,rfl⟩ := G.usedL i
    exact (w z).2.1
  have right (j) : d ≤ u.cost (G.j j) := by
    obtain ⟨z,rfl⟩ := G.usedR j
    exact (w z).2.2
  have exact_size (j) : u.cost (G.j j) = size N (G.B j) := by
    have m : max ‖u.O‖ u.core ≤ ρ*d :=
      (le_max_right _ _ : max ‖u.O‖ u.core ≤ u.cost (G.i (G.l e))).trans (left _)
    have h : max ‖u.O‖ u.core < d := by
      linarith only [m,pd,mul_le_mul_of_nonneg_right b.tiny pd.le]
    have eq := right j
    change d ≤ max (size N (G.B j)) (max ‖u.O‖ u.core) at eq
    exact max_eq_left (h.le.trans ((le_max_iff.mp eq).resolve_right (not_le.mpr h)))
  choose edge second using G.usedR
  let B : Batch G u (A.select sel) d ρ ζ :=
    ⟨pd,b.pos,b.tiny,b.pz,b.small,core,first,fun k => height (sel k),
      left,right,exact_size,start,initial,inside,pick,hit,dist,edge,second,e⟩
  obtain ⟨g,axis,r⟩ := B.rays p.unit seed (Nat.succ_pos _) near v tag'
  obtain ⟨t,L,H⟩ := b.apply B p tiny le axis r
  exact B.extremes t L H y

theorem side_with [ProperSpace E] (seed : Frame E) (b : SliceTest E q k ρ ζ ω K χ) :
    ∃ η ζ θ₀ : ℝ, 0 < η ∧ 0 < ζ ∧ ζ ≤ 1/2 ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ n l K, ∀ u, Disparate E u n l η θ ζ K χ := by
  obtain ⟨M,period⟩ := pow_unbounded_of_one_lt (1/ρ) (one_lt_two : (1:ℝ) < 2)
  obtain ⟨l,dir,near⟩ := mesh E 1 (div_pos b.pw (by norm_num : (0:ℝ) < 16))
  exact ⟨ρ,ζ,1/100000,b.pos,b.pz,b.half,by norm_num,fun _ _ cap =>
    ⟨_,_,K,fun _ => disparate seed b cap period.le near (Nat.lt_succ_self _)⟩⟩

theorem plain_slice (cuts : AnnularCuts E q D) (b : Accuracy ξ ω τ ρ ζ)
    (gap : 16 ≤ ω*K) (wide : 80000 ≤ ξ^2*K) :
    SliceTest E q (Tall.count q D) ρ ζ ω K none := by
  have pk : 0 < K := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) gap) b.pw.le
  have large : 1 ≤ K := by linarith only [mul_le_mul_of_nonneg_right b.omega pk.le,gap]
  refine ⟨b.pr,b.small,b.pz,b.span,b.zeta,b.pw,large,?_⟩
  intro S N G u o κ α θ d A g a p cap le axis r
  have rays : a.visit.Rays g ω := by
    refine ⟨axis,?_⟩
    intro k e
    let i := a.pick k e
    have pos : 0 < u.radius i := (A.lo_pos k).trans_le (a.dist k e).1
    change ‖S.W N i-u.O-u.radius i • g.T‖ ≤ ω/16*u.radius i
    rw [show S.W N i-u.O = u.radius i • u.ray i from Frame.dir_eq pos,
      ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos pos,mul_comm (ω/16)]
    exact mul_le_mul_of_nonneg_left (r k e) pos.le
  exact Visit.slice (a.valid p) (a.small_visit p cap) b rays
    (gap.trans (mul_le_mul_of_nonneg_left le b.pw.le))
    (wide.trans (mul_le_mul_of_nonneg_left le (sq_nonneg _))) cuts (Nat.le_succ _)

theorem side_uniform [ProperSpace E] (seed : Frame E) (cuts : AnnularCuts E q D) :
    ∃ η ζ θ₀ : ℝ, 0 < η ∧ 0 < ζ ∧ ζ ≤ 1/2 ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ n l K, ∀ u, Disparate E u n l η θ ζ K := by
  obtain ⟨ξ,ω,τ,ρ,ζ,b⟩ := accuracy
  let K := max (16/ω) (80000/ξ^2)
  have gap : 16 ≤ ω*K := by
    rw [mul_comm]; exact (div_le_iff₀ b.pw).mp (le_max_left _ _)
  have wide : 80000 ≤ ξ^2*K := by
    rw [mul_comm]; exact (div_le_iff₀ (sq_pos_of_pos b.px)).mp (le_max_right _ _)
  exact side_with seed (plain_slice cuts b gap wide)

theorem side [ProperSpace E] (seed : Frame E) (cuts : AnnularCuts E q D) : SideTest E q := by
  obtain ⟨η,ζ,θ₀,ep,zp,sz,pt,g⟩ := side_uniform seed cuts
  refine ⟨η,ζ,θ₀,ep,zp,sz,pt,?_⟩
  intro θ p cap
  obtain ⟨n,l,K,t⟩ := g θ p cap
  exact ⟨n,l,K,t q⟩

end Voronoi.Exponent.NearFoot
