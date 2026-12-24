import Voronoi.Ribbon.Lex

/-!
# Reusing the same class numbers inside all outer groups
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b c d D m K L M R : ℕ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {r : Finset S.label → ℕ} {w : ℕ → Finset S.label → ℕ}

open Timeline

def group (S : Sample R3 χ) (r : Finset S.label → ℕ) (k : ℕ) : Sample R3 χ :=
  S.within (piece S.M r k) (filter_subset _ _)

/-- Equal combined ranks force membership in a common radius band. -/
theorem together_band {v : ℕ → Finset S.label → ℕ}
    (a : ∀ l ∈ S.M.image r, ∀ i ∈ (group S r l).M, ∀ j ∈ (group S r l).M,
      v l i = v l j → Guard.band (group S r l) i = Guard.band (group S r l) j) :
    ∀ i ∈ S.M, ∀ j ∈ S.M, together S.M r v i = together S.M r v j →
      Guard.band S i = Guard.band S j := by
  intro i hi j hj h
  have eq : code r v i = code r v j := (index_strict (S.M.image (code r v))).injOn
    (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) h
  have w := congrArg ofLex eq
  have f : r i = r j := congrArg Prod.fst w
  have g : v (r i) i = v (r j) j := congrArg Prod.snd w
  rw [← f] at g
  exact a _ (mem_image_of_mem _ hi) i (mem_filter.mpr ⟨hi,rfl⟩) j (mem_filter.mpr ⟨hj,f.symm⟩) g

theorem together_order (outer : Limit univ (contract r (occurrences S.M)) m D)
    (inner : ∀ l ∈ S.M.image r, Schedule (group S r l) n d) :
    Schedule S (m*(n+1)+1) (D+d) := by
  unfold Schedule at inner
  choose! v a b using inner
  exact ⟨together S.M r v,together_band a,concat (S:=S) outer b⟩

/-- Choose one common class for the marks in each group and then combine
the schedules in a way that is stable on restrictions. -/
theorem gather {Q : Sample R3 χ → Prop}
    (merge : ∀ I (s : I ⊆ S.M),
      (∀ k ∈ I.image r, Schedule (group (S.within I s) r k) n d) → Q (S.within I s))
    (inner : ∀ l ∈ S.M.image r, Cover (fun T => Schedule T n d) a (group S r l)) :
    Cover Q a S := by
  unfold Cover at inner
  choose! v c good using inner
  let z := fun i => v (r i) i
  refine ⟨z,fun i hi => c _ (mem_image_of_mem _ hi) _ (mem_filter.mpr ⟨hi,rfl⟩),?_⟩
  intro I sub _ col
  apply merge I sub
  intro k hk
  let L := piece I r k
  have b : L ⊆ (group S r k).M := piece_sub _ _ sub
  have ne : L.Nonempty := by
    obtain ⟨i,m,e⟩ := mem_image.mp hk
    exact ⟨i,mem_filter.mpr ⟨m,e⟩⟩
  refine good k (image_mono _ sub hk) L b ne ?_
  intro i m j n
  obtain ⟨p,h⟩ := mem_filter.mp m
  obtain ⟨q,g⟩ := mem_filter.mp n
  have t := col _ p _ q
  unfold z at t
  rwa [h,g] at t

theorem stack (outer : Limit univ (contract r (occurrences S.M)) m D)
    (inner : ∀ l ∈ S.M.image r, Cover (fun T => Schedule T n d) a (group S r l)) :
    Cover (fun T => Schedule T (m*(n+1)+1) (D+d)) a S := by
  refine gather (r:=r) ?_ inner
  intro I sub
  exact together_order (S:=S.within I sub) (r:=r)
    (outer.sub (subset_univ _) (fun e _ => image_mono _ (occurrences_sub sub e)))

theorem plan {c : Finset S.label → ℕ}
    (b : ∀ i ∈ S.M, ∀ j ∈ S.M, c i = c j → Guard.band S i = Guard.band S j) :
    ∃ p : Banded.Plan S, p.group = c := by
  have make (n : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S.M, c i = n → S.r i ∈ Set.Icc t (2*t) := by
    by_cases h : ∃ i ∈ S.M, c i = n
    · obtain ⟨i,m,e⟩ := h
      exact ⟨2^Guard.band S i,by positivity,fun _ l a => Dyadic.band (S.positive_r _ l)
        (b _ l _ m (a.trans e.symm))⟩
    exact ⟨1,one_pos,fun _ m e => False.elim (h ⟨_,m,e⟩)⟩
  choose u pos a using make
  exact ⟨⟨c,u,pos,fun i m => a _ i m rfl⟩,rfl⟩

theorem costs_at {J : ℕ} (m : ℕ) (f : ℕ → ℕ) (s : Agreement.Bound J f) :
    Guard.Bound (χ:=χ) (fun S => Schedule S m (f (levels S.n))) (Agreement.Bound J) := by
  obtain ⟨l,h,v⟩ := Banded.compose_at J χ m s
  refine ⟨l,h,?_⟩
  rintro S ⟨c,b,t⟩
  obtain ⟨p,rfl⟩ := plan b
  exact v p t

theorem costs (m : ℕ) (f : ℕ → ℕ) (s : Slow f) :
    Guard.Bound (χ:=χ) (fun S => Schedule S m (f (levels S.n))) := by
  exact (costs_at m f s.iterated).classical_rate

theorem count_cover {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (a : ℕ) {Q : Sample R3 χ → Prop} (d : Guard.Bound (χ:=χ) Q Λ) :
    Guard.Bound (χ:=χ) (Cover Q a) Λ := by
  refine d.partition a ?_
  rintro S ⟨z,b,t⟩
  refine ⟨ℕ,z,?_,?_⟩
  · have sub : S.M.image z ⊆ range a := by
      intro c h
      obtain ⟨i,m,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (b _ m)
    convert (card_le_card sub).trans_eq (card_range a) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i m
  exact t _ (fun _ h => (mem_fiber.mp h).1) ⟨i,self_fiber z m⟩
    (fun _ l _ r => (mem_fiber.mp l).2.trans (mem_fiber.mp r).2.symm)

end
end Voronoi.Ribbon
