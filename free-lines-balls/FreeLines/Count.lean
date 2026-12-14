import FreeLines.Construction

/-!
# Counting the lines

We first choose one common scale. Then we perturb the entire configuration
and count actual affine subspaces, distinguishing the four branches even
when they have the same set of contacts.
-/

open Filter Function
open scoped Topology

noncomputable section
namespace FreeLines

variable {a b c n : ℕ} {D L s : ℝ} {ι κ : Type*}

def Many (D : ℝ) (N : ℕ) (P : ι → Space) : Prop :=
  Separated D P ∧ ∃ S : Finset Line, S.card = N ∧ ∀ l ∈ S, Vertex P l

abbrev Choice (a b c : ℕ) := Fin a × Fin b × Fin c × Bool × Bool

def realizes (L s : ℝ) (P : Label a b c → Space) (w : Choice a b c) (l : Chart) :=
  Certificate (hits w.1 w.2.1 w.2.2.1) P l ∧
  branch (s*grid 4 w.1) (s^2*grid L w.2.2.1) w.2.2.2.1 w.2.2.2.2 l

theorem realizes_unique {P : Label a b c → Space} {u v : Choice a b c} {l : Chart}
    (hu : realizes L s P u l) (hv : realizes L s P v l) : u = v := by
  rcases u with ⟨i,k,j,e,f⟩
  rcases v with ⟨i',k',j',e',f'⟩
  have eq (m : Label a b c) : m ∈ labels (hits i k j) ↔ m ∈ labels (hits i' k' j') :=
    (hu.1.mem_iff m).trans (hv.1.mem_iff m).symm
  have hi : i = i' := by simpa [labels,hits] using eq (.inl i)
  have hj : j = j' := by simpa [labels,hits] using eq (.inr (.inr j))
  have g : k.castSucc = k'.castSucc ∨ k.castSucc = k'.succ := by
    simpa [labels,hits] using eq (.inr (.inl k.castSucc))
  have h : k'.castSucc = k.castSucc ∨ k'.castSucc = k.succ := by
    simpa [labels,hits] using (eq (.inr (.inl k'.castSucc))).symm
  have hk : k = k' := by
    apply Fin.ext
    rcases g with t|t
    · exact congrArg (fun m : Fin (b+1) => m.val) t
    rcases h with d|d
    · exact congrArg (fun m : Fin (b+1) => m.val) d.symm
    have d₁ : k.val = k'.val+1 := congrArg Fin.val t
    have d₂ : k'.val = k.val+1 := congrArg Fin.val d
    omega
  subst i' j' k'
  have ee : e = e' ∧ f = f' := hu.2.unique hv.2
  rw [ee.1, ee.2]

theorem count_realizations {P : Label a b c → Space} (h : Separated D P)
    (all : ∀ w : Choice a b c, ∃ l, realizes L s P w l) :
    Many D (4*a*b*c) P := by
  choose l hl using all
  have inj : Injective (fun w => graph (l w)) := by
    intro u v e
    have eq := graph_injective e
    exact realizes_unique (hl u) (eq.symm ▸ hl v)
  let g : Choice a b c ↪ Line := ⟨_, inj⟩
  refine ⟨h, Finset.univ.map g, ?_, ?_⟩
  · simp [Choice]
    ring
  · intro m hm
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hm
    exact (hl w).1.vertex (distinct_hits _ _ _)

theorem nearby_realizations {Q : Label a b c → Space} (hsep : Separated D Q)
    (hs : ∀ w : Choice a b c, ∃ l, realizes L s Q w l) :
    ∀ᶠ P in 𝓝 Q, Many D (4*a*b*c) P := by
  have ne : ∀ᶠ P in 𝓝 Q, ∀ w : Choice a b c,
      ∃ l, realizes L s P w l := by
    apply eventually_all.mpr
    intro w
    obtain ⟨l,hc,hb⟩ := hs w
    exact hc.nearby hb.nearby
  filter_upwards [hsep.nearby, ne] with P hp ha
  exact count_realizations hp ha

theorem scene_many (hL : 2 < L) (hD : D < L) (a b c : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ P in 𝓝 (scene a b c L s), Many D (4*a*b*c) P := by
  have all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : Choice a b c,
      ∃ l, realizes L s (scene a b c L s) w l := by
    apply eventually_all.mpr
    rintro ⟨i,k,j,e,f⟩
    exact one_branch hL i k j e f
  have sep := scene_eventually (a := a) (b := b) (c := c) (by linarith : 0 < L) hD
  filter_upwards [sep, all] with s hsep hs
  exact nearby_realizations hsep hs

private theorem labels_four {f : ι → κ} (q : Quad ι) :
    labels (four q f) = (labels q).map f := rfl

theorem Vertex.relabel {P : ι → Space} {l : Line} (h : Vertex P l) (e : ι ≃ κ) :
    Vertex (P ∘ e.symm) l := by
  obtain ⟨hd,z,q,rfl,hq,ht,hu,hr⟩ := h
  refine ⟨hd,z,four q e,rfl,?_,?_,?_,?_⟩
  · rw [labels_four]
    exact hq.map e.injective
  · intro i hi
    rw [labels_four] at hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    simpa using ht j hj
  · intro i hi
    apply hu
    intro he
    exact hi (by rw [labels_four]; exact List.mem_map.mpr ⟨_,he,e.apply_symm_apply i⟩)
  · have eq : distances (four q e) (P ∘ e.symm) = distances q P := by
      funext y
      simp [distances, four]
    rwa [eq]

theorem Many.relabel {P : ι → Space} {N : ℕ} (h : Many D N P) (e : ι ≃ κ) :
    Many D N (P ∘ e.symm) := by
  obtain ⟨hd,S,hs,hS⟩ := h
  exact ⟨fun i j ne => hd _ _ (e.symm.injective.ne ne), S, hs,
    fun l hl => (hS l hl).relabel e⟩

/-- An open set of arbitrarily well separated configurations. Both a + b + 1 + c
and the number 4abc include the extra axial center and the two independent signs. -/
theorem open_construction (D : ℝ) (a b c : ℕ) (h : a+b+1+c = n) :
    ∃ U : Set (Fin n → Space), IsOpen U ∧ U.Nonempty ∧ ∀ P ∈ U, Many D (4*a*b*c) P := by
  let L := max D 2 + 1
  have hL : 2 < L := lt_of_le_of_lt (le_max_right D 2) (lt_add_one _)
  have hD : D < L := lt_of_le_of_lt (le_max_left D 2) (lt_add_one _)
  obtain ⟨s,hs⟩ := (scene_many hL hD a b c).exists
  have hc : Fintype.card (Label a b c) = Fintype.card (Fin n) := by
    simp [Label]
    omega
  let e := Fintype.equivOfCardEq hc
  let Q := scene a b c L s ∘ e.symm
  have t : Tendsto (fun P : Fin n → Space => P ∘ e) (𝓝 Q) (𝓝 (scene a b c L s)) := by
    have eq : Q ∘ e = scene a b c L s := by ext i; simp [Q]
    have cts : Continuous (fun P : Fin n → Space => P ∘ e) := by
      apply continuous_pi
      intro i
      exact continuous_apply _
    exact eq ▸ (cts.continuousAt (x := Q))
  have ne : ∀ᶠ P in 𝓝 Q, Many D (4*a*b*c) P := by
    filter_upwards [t.eventually hs] with P hp
    have he : (P ∘ e) ∘ e.symm = P := by ext i; simp
    rw [← he]
    exact hp.relabel e
  obtain ⟨U,hu,ho,hq⟩ := eventually_nhds_iff.mp ne
  exact ⟨U,ho,⟨_,hq⟩,hu⟩

end FreeLines
