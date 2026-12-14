import Voronoi.Exponent.ArcSide

/-!
# Separated contacts on the short arc

Both sides can have comparisons in different regimes. The number of
radial samples is the sum of the comparison budget and the selection
cut budget plus one. All other estimates are uniform.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E} {V : Finset ι}
variable {l : ι → α} {m : ι → β}
variable {s : Scale E} {f g h : Frame E} {O U W X Q R : E}
variable {v b c K δ σ ξ η ε r u d : ℝ} {a : ℕ → ℝ} {n i : ℕ} {C : Finset ℝ}

/-- The two groups together. For each tested label there is at
least one incident edge. -/
structure Both (s : Scale E) (A : α → Site E) (B : β → Site E)
    (i : α) (j : β) (X : E) : Prop where
  tie : s.f (A i) X = s.f (B j) X
  left : ∀ k, i ≠ k → s.f (A k) X < s.f (A i) X
  right : ∀ k, j ≠ k → s.f (B k) X < s.f (B j) X

structure BipartiteWins (s : Scale E) (O U W : E) (A : α → Site E) (B : β → Site E)
    (V : Finset ι) (l : ι → α) (m : ι → β) (n : ℕ) (σ : ℝ) (a : ℕ → ℝ) : Prop where
  usedLeft : ∀ i, ∃ z ∈ V, l z = i
  usedRight : ∀ i, ∃ z ∈ V, m z = i
  start : ∀ z ∈ V, ∃ X, ‖X-O‖ ≤ σ ∧ Both s A B (l z) (m z) X
  later : ∀ k ∈ Finset.range n, ∀ z ∈ V,
    ∃ X, Arc O U W X (a k) σ ∧ Both s A B (l z) (m z) X

theorem weak_of_strict {F : α → ℝ} {i : α}
    (h : ∀ j, i ≠ j → F j < F i) : ∀ j, F j ≤ F i := by
  intro j
  by_cases e : i = j
  · rw [e]
  · exact (h j e).le

theorem BipartiteWins.left (h : BipartiteWins s O U W A B V l m n σ a) :
    RoleWins s O U W A n σ a := by
  constructor
  · intro j
    obtain ⟨z,hz,rfl⟩ := h.usedLeft j
    obtain ⟨X,p,win⟩ := h.start _ hz
    exact ⟨X,p,weak_of_strict (F:=fun j => s.f (A j) X) win.left⟩
  · intro k hk j
    obtain ⟨z,hz,rfl⟩ := h.usedLeft j
    obtain ⟨X,p,win⟩ := h.later _ hk _ hz
    exact ⟨X,p,weak_of_strict (F:=fun j => s.f (A j) X) win.left⟩

theorem BipartiteWins.right (h : BipartiteWins s O U W A B V l m n σ a) :
    RoleWins s O U W B n σ a := by
  constructor
  · intro j
    obtain ⟨z,hz,rfl⟩ := h.usedRight j
    obtain ⟨X,p,win⟩ := h.start _ hz
    exact ⟨X,p,weak_of_strict (F:=fun j => s.f (B j) X) win.right⟩
  · intro k hk j
    obtain ⟨z,hz,rfl⟩ := h.usedRight j
    obtain ⟨X,p,win⟩ := h.later _ hk _ hz
    exact ⟨X,p,weak_of_strict (F:=fun j => s.f (B j) X) win.right⟩

/-- After finite cuts, the one-variable predicate for a win on the
given slice is constant on each retained interval. -/
def SliceCuts (s : Scale E) (g : Frame E) (O : E)
    (A : α → Site E) (B : β → Site E) (V : Finset ι) (l : ι → α) (m : ι → β)
    (n : ℕ) (a : ℕ → ℝ) (v η : ℝ) (C : Finset ℝ) : Prop :=
  ∀ k ∈ Finset.range n, (∀ t ∈ span a v k, t ∉ C) → ∀ z ∈ V,
    ∀ x ∈ span a v k, ∀ y ∈ span a v k,
    (∃ X, Slice g O x η X ∧ Both s A B (l z) (m z) X) →
    ∃ Y, Slice g O y η Y ∧ Both s A B (l z) (m z) Y

variable [Fintype α] [Fintype β]

theorem BipartiteWins.choose (wins : BipartiteWins s O U W A B V l m n σ a)
    (left : Reference s g f O A Q K r ξ ε d) (right : Reference s g h O B R K r ξ ε d)
    (list : Samples n ξ δ c K r σ a) (limit : r ≤ 1) (lo : c ≤ v) (hi : v ≤ K)
    (line : U = v • g.T) (size : ‖W‖ ≤ K) (target : δ ≤ ξ) (acc : Accuracy K ξ η ε 1)
    (many : C.card + (Fintype.card α ^ 2 + Fintype.card β ^ 2) < n) :
    ∃ k ∈ Finset.range n, (∀ t ∈ span a v k, t ∉ C) ∧
      (∀ i j, Ready s f g O A K η ε (span a v k) i j) ∧
      (∀ i j, Ready s h g O B K η ε (span a v k) i j) := by
  classical
  let L : Finset ((α × α) ⊕ (β × β)) := Finset.univ
  let P : (α × α) ⊕ (β × β) → ℕ → Prop :=
    Sum.elim (fun p k => Ready s f g O A K η ε (span a v k) p.1 p.2)
      (fun p k => Ready s h g O B K η ε (span a v k) p.1 p.2)
  have total : C.card + L.card < (Finset.range n).card := by
    simpa [L,pow_two] using many
  have unique : ∀ j ∈ L, ∀ i ∈ Finset.range n, ∀ k ∈ Finset.range n,
      ¬ P j i → ¬ P j k → i = k := by
    rintro (p|p) _
    · exact left.test list limit lo hi line size target acc wins.left p.1 p.2
    · exact right.test list limit lo hi line size target acc wins.right p.1 p.2
  obtain ⟨k,hk,free,ready⟩ := select_run total (list.candidates (list.pc.trans_le lo)).disj unique
  exact ⟨k,hk,free,fun i j => ready (.inl (i,j)) (Finset.mem_univ _),
    fun i j => ready (.inr (i,j)) (Finset.mem_univ _)⟩

/-- The short-arc reduction for the separated test. -/
theorem BipartiteWins.leaf (wins : BipartiteWins s O U W A B V l m n σ a)
    (left : Reference s g f O A Q K r ξ ε d) (right : Reference s g h O B R K r ξ ε d)
    (list : Samples n ξ δ c K r σ a) (limit : r ≤ 1) (lo : c ≤ v) (hi : v ≤ K)
    (line : U = v • g.T) (size : ‖W‖ ≤ K) (target : δ ≤ ξ) (acc : Accuracy K ξ η ε 1)
    (width : 4*δ ≤ η) (tiny : η ≤ 1)
    (many : C.card + (Fintype.card α ^ 2 + Fintype.card β ^ 2) < n)
    (cuts : SliceCuts s g O A B V l m n a v η C)
    (pu : 0 < u) (normal : Q-R = u • g.N) (small : 2*d ≤ u*ε)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    ∃ z ∈ V, (∀ x ∈ V, l x = l z → x = z) ∨ (∀ x ∈ V, m x = m z → x = z) := by
  obtain ⟨k,hk,free,ready,ready'⟩ :=
    wins.choose left right list limit lo hi line size target acc many
  obtain ⟨pt,inc,tiny'⟩ := list.center lo hi k
  have ht : a k*v ∈ span a v k := inc ⟨by linarith,by linarith⟩
  have hit (z : ι) (hz : z ∈ V) :
      ∃ X, Slice g O (a k*v) η X ∧ Both s A B (l z) (m z) X := by
    obtain ⟨X,arc,win⟩ := wins.later k hk z hz
    obtain ⟨x,hx,p⟩ := (list.along lo line size hk arc).slice pt
      (by linarith only [width,tiny]) width
    exact cuts k hk free z hz x hx _ ht ⟨X,p,win⟩
  choose! P loc p using hit
  exact separated (left.side acc.big tiny' ready (P:=P) (V:=V) (labels:=l)
      (fun z hz => (p z hz).left))
    (right.side acc.big tiny' ready' (labels:=m) (fun z hz => (p z hz).right))
    pt ht tiny loc (fun z hz => (p z hz).tie) pu normal small ne simple

end Voronoi.Exponent.Local
