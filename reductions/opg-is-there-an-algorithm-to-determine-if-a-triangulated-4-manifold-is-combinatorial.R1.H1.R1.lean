import OMAReductions.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1

-- Reduction opg-is-there-an-algorithm-to-determine-if-a-triangulated-4-manifold-is-combinatorial.R1.H1.R1 of step opg-is-there-an-algorithm-to-determine-if-a-triangulated-4-manifold-is-combinatorial.R1.H1
-- Credit: @GTXFerrari

namespace OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1_H1_R1
open OMA.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial
open OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1 (mem_vertices visible)
open Finset

private lemma link_mem {g : Finset ℕ} {K : Finset (Finset ℕ)} {v : ℕ} :
    g ∈ link K v ↔ v ∉ g ∧ insert v g ∈ K := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    obtain ⟨mk,mv⟩ := mem_filter.mp hf
    exact ⟨notMem_erase _ _, by rwa [insert_erase mv]⟩
  · rintro ⟨out,h⟩
    exact mem_image.mpr ⟨insert v g,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert out⟩

private lemma star {K : Finset (Finset ℕ)} {v : ℕ} {σ : Finset ℕ} (out : v ∉ σ) :
    K.filter (fun f => insert v σ ⊆ f) =
      ((link K v).filter (fun g => σ ⊆ g)).image (insert v) := by
  ext f
  constructor
  · intro h
    obtain ⟨mk,hf⟩ := mem_filter.mp h
    obtain ⟨mv,ss⟩ := insert_subset_iff.mp hf
    exact mem_image.mpr ⟨f.erase v, mem_filter.mpr
      ⟨link_mem.mpr ⟨notMem_erase _ _,by rwa [insert_erase mv]⟩,subset_erase.mpr ⟨ss,out⟩⟩,
      insert_erase mv⟩
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    obtain ⟨mg,ss⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨(link_mem.mp mg).2,insert_subset_iff.mpr
      ⟨mem_insert_self _ _,ss.trans (subset_insert _ _)⟩⟩

private lemma link_untouched {K : Finset (Finset ℕ)} {v : ℕ} {σ : Finset ℕ} (out : v ∉ σ) :
    link (K.filter (fun f => ¬ insert v σ ⊆ f)) v =
      (link K v).filter (fun g => ¬ σ ⊆ g) := by
  ext g
  have eq : insert v σ ⊆ insert v g ↔ σ ⊆ g := by
    rw [insert_subset_iff, and_iff_right (mem_insert_self _ _)]
    constructor
    · intro sub x hx
      exact (mem_insert.mp (sub hx)).resolve_left (ne_of_mem_of_not_mem hx out)
    · exact fun h => h.trans (subset_insert _ _)
  simp only [mem_filter, link_mem, eq, and_assoc]

private lemma link_union (A B : Finset (Finset ℕ)) (v : ℕ) :
    link (A ∪ B) v = link A v ∪ link B v := by
  ext
  simp only [link_mem,mem_union,and_or_left]

private lemma link_patch {v : ℕ} {S σ : Finset ℕ} (out : v ∉ S) (oσ : v ∉ σ) :
    link ((insert v σ).image (fun y => (insert v S).erase y)) v =
      σ.image (fun y => S.erase y) := by
  ext g
  rw [link_mem]
  constructor
  · rintro ⟨og,h⟩
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    rcases mem_insert.mp hy with heq | m
    · subst y
      have no := notMem_erase v (insert v S)
      rw [eq] at no
      exact (no (mem_insert_self _ _)).elim
    have ne := ne_of_mem_of_not_mem m oσ
    refine mem_image.mpr ⟨y,m,?_⟩
    rw [erase_insert_of_ne ne.symm] at eq
    have e := congrArg (fun f : Finset ℕ => f.erase v) eq
    simpa only [erase_insert og, erase_insert (show v ∉ S.erase y from
      fun h => out (mem_of_mem_erase h))] using e
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨fun h => out (mem_of_mem_erase h), mem_image.mpr
      ⟨y,mem_insert_of_mem hy,erase_insert_of_ne (ne_of_mem_of_not_mem hy oσ).symm⟩⟩

/-- Visibility in a link excludes the center from the support. -/
private lemma available {K : Finset (Finset ℕ)} {v : ℕ} {τ u : Finset ℕ}
    (ht : 1 < τ.card) (h : τ.image (fun y => u.erase y) ⊆ link K v) :
    v ∉ u ∧ u ⊆ K.biUnion id := by
  have all := visible ht h
  have get (x) (hx : x ∈ u) : v ≠ x ∧ x ∈ K.biUnion id := by
    obtain ⟨g,hg,xg⟩ := mem_vertices.mp (all hx)
    obtain ⟨out,m⟩ := link_mem.mp hg
    exact ⟨(ne_of_mem_of_not_mem xg out).symm,mem_vertices.mpr ⟨_,m,mem_insert_of_mem xg⟩⟩
  exact ⟨fun hv => (get v hv).1 rfl,fun x hx => (get x hx).2⟩

private lemma cone_patch {v : ℕ} {τ u : Finset ℕ} (out : v ∉ τ) :
    (τ.image (fun x => u.erase x)).image (insert v) =
      τ.image (fun x => (insert v u).erase x) := by
  rw [image_image]
  refine image_congr fun x hx => ?_
  exact (erase_insert_of_ne (ne_of_mem_of_not_mem hx out).symm).symm

private lemma link_center {K : Finset (Finset ℕ)} {v : ℕ} (h : (link K v).Nonempty) :
    v ∈ K.biUnion id := by
  obtain ⟨g,hg⟩ := h
  exact mem_vertices.mpr ⟨_,(link_mem.mp hg).2,mem_insert_self _ _⟩

/-- A link move whose complementary simplex is absent from the ambient
complex lifts to a single Pachner move with no new vertex. A chosen missing
five-set s stays missing unless the move is supported on exactly s. -/
lemma lift_free {K : Finset (Finset ℕ)} {v : ℕ} {s σ τ : Finset ℕ}
    (cs : s.card = 5) (vs : v ∉ s) (absent : ∀ f ∈ K, ¬ s ⊆ f)
    (ht : 1 < τ.card) (dis : Disjoint σ τ)
    (dim : σ.card + τ.card = 5) (diff : σ ∪ τ ≠ s)
    (patch : (link K v).filter (fun f => σ ⊆ f) =
      τ.image (fun x => (σ ∪ τ).erase x))
    (free : ∀ f ∈ K, ¬ τ ⊆ f) :
    ∃ J, PachnerMove 4 K J ∧ J.biUnion id ⊆ K.biUnion id ∧
      (∀ f ∈ J, ¬ s ⊆ f) ∧
      link J v = (link K v).filter (fun f => ¬ σ ⊆ f) ∪
        σ.image (fun y => (σ ∪ τ).erase y) := by
  have sub : τ.image (fun x => (σ ∪ τ).erase x) ⊆ link K v :=
    patch ▸ filter_subset _ _
  obtain ⟨out,inside⟩ := available ht sub
  have oσ : v ∉ σ := fun h => out (mem_union_left _ h)
  have oτ : v ∉ τ := fun h => out (mem_union_right _ h)
  have τne : τ.Nonempty := card_pos.mp (by omega)
  have hv := link_center ((τne.image _).mono sub)
  let J := K.filter (fun f => ¬ insert v σ ⊆ f) ∪
    (insert v σ).image (fun y => (insert v (σ ∪ τ)).erase y)
  have supports (f) (hf : f ∈ J) : f ∈ K ∨ f ⊆ insert v (σ ∪ τ) := by
    rcases mem_union.mp hf with h|h
    · exact .inl (mem_filter.mp h).1
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact .inr (erase_subset _ _)
  refine ⟨J,?_,?_,?_,?_⟩
  · refine ⟨insert v σ,τ,insert_nonempty _ _,τne,disjoint_insert_left.mpr ⟨oτ,dis⟩,
      ?_,?_,free,?_⟩
    · rw [card_insert_of_notMem oσ]; omega
    · rw [star oσ,patch,insert_union,cone_patch oτ]
    · simp only [J,insert_union]
  · intro x hx
    obtain ⟨f,m,hf⟩ := mem_vertices.mp hx
    rcases supports f m with h|h
    · exact mem_vertices.mpr ⟨f,h,hf⟩
    · exact (insert_subset_iff.mpr ⟨hv,inside⟩) (h hf)
  · intro f hf h
    rcases supports f hf with k|k
    · exact absent f k h
    · have sub' : s ⊆ σ ∪ τ := by
        intro x hx
        exact (mem_insert.mp (k (h hx))).resolve_left (ne_of_mem_of_not_mem hx vs)
      exact diff (eq_of_subset_of_card_le sub' (by rw [card_union_of_disjoint dis]; omega)).symm
  · unfold J
    rw [link_union, link_untouched oσ, link_patch out oσ]

/-- A boundary link on five vertices can be removed whenever the
opposite facet is missing. The move strictly reduces the support. -/
lemma remove_center {K : Finset (Finset ℕ)} {v : ℕ} {s : Finset ℕ}
    (cs : s.card = 5) (vs : v ∉ s) (absent : ∀ f ∈ K, ¬ s ⊆ f)
    (doneLink : link K v = s.image (fun x => s.erase x)) :
    ∃ J, PachnerMove 4 K J ∧ (J.biUnion id).card < (K.biUnion id).card := by
  have sn : s.Nonempty := card_pos.mp (by omega)
  have hv : v ∈ K.biUnion id := link_center (by rw [doneLink]; exact sn.image _)
  have sub : s ⊆ K.biUnion id := (available (show 1 < s.card by omega) doneLink.ge).2
  let J := K.filter (fun f => ¬ v ∈ f) ∪ {s}
  refine ⟨J,?_,?_⟩
  · refine ⟨{v},s,singleton_nonempty _,sn,by simpa using vs,by simp [cs],?_,absent,?_⟩
    · have eq := star (K := K) (σ := ∅) (v := v) (by simp)
      simp only [empty_subset,filter_true,doneLink] at eq
      simpa [singleton_union] using eq.trans (cone_patch vs)
    · simp [J, singleton_union,erase_insert vs]
  · have strict : J.biUnion id ⊆ (K.biUnion id).erase v := by
      intro x hx
      obtain ⟨f,m,xf⟩ := mem_vertices.mp hx
      apply mem_erase.mpr
      rcases mem_union.mp m with h|h
      · obtain ⟨mf,out⟩ := mem_filter.mp h
        exact ⟨ne_of_mem_of_not_mem xf out, mem_vertices.mpr ⟨f,mf,xf⟩⟩
      · rw [mem_singleton.mp h] at xf
        exact ⟨ne_of_mem_of_not_mem xf vs,sub xf⟩
    exact (card_le_card strict).trans_lt (card_lt_card (erase_ssubset hv))

private lemma unbound {K J : Finset (Finset ℕ)} {u : ℕ}
    (h : Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ u ∧ (B.biUnion id).card ≤ u ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K J) :
    CombEquiv 4 K J := by
  induction h with
  | rel _ _ h => exact .rel _ _ h.2.2
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private lemma enlarge {K J : Finset (Finset ℕ)} {u d : ℕ} (le : u ≤ d)
    (h : Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ u ∧ (B.biUnion id).card ≤ u ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K J) :
    Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ d ∧ (B.biUnion id).card ≤ d ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K J := by
  induction h with
  | rel _ _ h => exact .rel _ _ ⟨h.1.trans le,h.2.1.trans le,h.2.2⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Follow a link simplification from the front. A free step lifts directly.
Only when the complementary face already occurs elsewhere is the second
hypothesis invoked. Early exits with fewer vertices suffice. -/
private lemma peel {m d : ℕ} {c : ℕ → ℕ} (md : m ≤ d) (cd : c m ≤ d)
    (detour : ∀ (m : ℕ) (K : Finset (Finset ℕ)) (v : ℕ) (s σ τ : Finset ℕ),
    (K.biUnion id).card ≤ m → CombEquiv 4 K (sphere 4) →
    s.card = 5 → v ∉ s → (∀ f ∈ K, ¬ s ⊆ f) →
    σ.Nonempty → 1 < τ.card → Disjoint σ τ → σ.card + τ.card = 5 → σ ∪ τ ≠ s →
    (link K v).filter (fun f => σ ⊆ f) = τ.image (fun x => (σ ∪ τ).erase x) →
    (∀ f ∈ link K v, ¬ τ ⊆ f) → (∃ f ∈ K, τ ⊆ f) →
    let L := (link K v).filter (fun f => ¬ σ ⊆ f) ∪
      σ.image (fun y => (σ ∪ τ).erase y)
    Relation.ReflTransGen (fun A B : Finset (Finset ℕ) =>
      ∃ σ τ : Finset ℕ, σ.Nonempty ∧ 1 < τ.card ∧ Disjoint σ τ ∧
        σ.card + τ.card = 5 ∧ σ ∪ τ ≠ s ∧
        A.filter (fun f => σ ⊆ f) = τ.image (fun x => (σ ∪ τ).erase x) ∧
        (∀ f ∈ A, ¬ τ ⊆ f) ∧
        B = A.filter (fun f => ¬ σ ⊆ f) ∪ σ.image (fun y => (σ ∪ τ).erase y)) L (s.image (fun x => s.erase x)) →
    ∃ J, Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ c m ∧ (B.biUnion id).card ≤ c m ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K J ∧
      ((J.biUnion id).card < (K.biUnion id).card ∨
        ((J.biUnion id).card ≤ (K.biUnion id).card ∧ (∀ f ∈ J, ¬ s ⊆ f) ∧ link J v = L)))
    {v : ℕ} {s : Finset ℕ} (cs : s.card = 5) (vs : v ∉ s)
    {L : Finset (Finset ℕ)}
    (route : Relation.ReflTransGen (fun A B : Finset (Finset ℕ) =>
      ∃ σ τ : Finset ℕ, σ.Nonempty ∧ 1 < τ.card ∧ Disjoint σ τ ∧
        σ.card + τ.card = 5 ∧ σ ∪ τ ≠ s ∧
        A.filter (fun f => σ ⊆ f) = τ.image (fun x => (σ ∪ τ).erase x) ∧
        (∀ f ∈ A, ¬ τ ⊆ f) ∧
        B = A.filter (fun f => ¬ σ ⊆ f) ∪ σ.image (fun y => (σ ∪ τ).erase y)) L (s.image (fun x => s.erase x))) :
    ∀ K : Finset (Finset ℕ), link K v = L → (K.biUnion id).card ≤ m →
      CombEquiv 4 K (sphere 4) → (∀ f ∈ K, ¬ s ⊆ f) →
      ∃ J, (J.biUnion id).card < (K.biUnion id).card ∧
        Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ d ∧ (B.biUnion id).card ≤ d ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K J := by
  induction route using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro K eq km _ absent
    obtain ⟨J,mv,lt⟩ := remove_center cs vs absent eq
    exact ⟨J,lt,.rel _ _ ⟨km.trans md,lt.le.trans (km.trans md),.inl mv⟩⟩
  | @head L M move rest ih =>
    intro K eq km pos absent
    subst L
    obtain ⟨σ,τ,ns,ht,dis,dim,diff,patch,miss,rfl⟩ := move
    have next (J : Finset (Finset ℕ)) (le : (J.biUnion id).card ≤ (K.biUnion id).card)
        (away : ∀ f ∈ J, ¬ s ⊆ f)
        (good : link J v = (link K v).filter (fun f => ¬ σ ⊆ f) ∪
          σ.image (fun y => (σ ∪ τ).erase y))
        (path : Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ d ∧ (B.biUnion id).card ≤ d ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K J) :
        ∃ Q, (Q.biUnion id).card < (K.biUnion id).card ∧
          Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ d ∧ (B.biUnion id).card ≤ d ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K Q := by
      have pj : CombEquiv 4 J (sphere 4) := .trans _ _ _ (.symm _ _ (unbound path)) pos
      obtain ⟨Q,lt,last⟩ := ih J good (le.trans km) pj away
      exact ⟨Q,lt.trans_le le,.trans _ _ _ path last⟩
    by_cases free : ∀ f ∈ K, ¬ τ ⊆ f
    · obtain ⟨J,mv,sub,away,good⟩ := lift_free cs vs absent ht dis dim diff patch free
      have le := card_le_card sub
      exact next J le away good (.rel _ _
        ⟨km.trans md,le.trans (km.trans md),.inl mv⟩)
    · push Not at free
      obtain ⟨J,path,exit⟩ :=
        detour m K v s σ τ km pos cs vs absent ns ht dis dim diff patch miss free rest
      rcases exit with smaller|⟨le,away,good⟩
      · exact ⟨J,smaller,enlarge cd path⟩
      · exact next J le away good (enlarge cd path)

private lemma vertex_input (L : List (List ℕ)) (h : IsComb4Manifold (decode L)) :
    ((decode L).biUnion id).card ≤ L.length * 5 := by
  have count : (decode L).card ≤ L.length := by
    unfold decode
    simpa using (List.toFinset_card_le (L.map List.toFinset))
  exact (card_biUnion_le_card_mul (decode L) id 5
    (fun a ha => (h.2.1 a ha).le)).trans (Nat.mul_le_mul_right _ count)

private lemma sphere_bound : ((sphere 4).biUnion id).card ≤ 6 := by
  have sub : (sphere 4).biUnion id ⊆ Finset.range 6 := by
    intro x hx
    obtain ⟨f,m,h⟩ := mem_vertices.mp hx
    exact (mem_powersetCard.mp m).1 h
  exact (card_le_card sub).trans (by simp)


-- Enter a configuration with an abstract simplification of one vertex link.
-- The 3-dimensional moves introduce no new vertex (|τ| ≥ 2) and avoid the
-- five-set s supporting the intended final boundary. Nothing here requires
-- their complementary faces to be missing outside the star.
def H1 : Prop :=
  ∃ b : ℕ → ℕ, Computable b ∧
  ∀ (m : ℕ) (K : Finset (Finset ℕ)), (K.biUnion id).card ≤ m →
    CombEquiv 4 K (sphere 4) → ¬ Relabel (sphere 4) K →
    ∃ (J : Finset (Finset ℕ)) (v : ℕ) (s : Finset ℕ),
    (J.biUnion id).card ≤ (K.biUnion id).card ∧
    Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ b m ∧ (B.biUnion id).card ≤ b m ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K J ∧
    s.card = 5 ∧ v ∉ s ∧ (∀ f ∈ J, ¬ s ⊆ f) ∧
    Relation.ReflTransGen (fun A B : Finset (Finset ℕ) =>
      ∃ σ τ : Finset ℕ, σ.Nonempty ∧ 1 < τ.card ∧ Disjoint σ τ ∧
        σ.card + τ.card = 5 ∧ σ ∪ τ ≠ s ∧
        A.filter (fun f => σ ⊆ f) = τ.image (fun x => (σ ∪ τ).erase x) ∧
        (∀ f ∈ A, ¬ τ ⊆ f) ∧
        B = A.filter (fun f => ¬ σ ⊆ f) ∪ σ.image (fun y => (σ ∪ τ).erase y))
      (link J v) (s.image (fun x => s.erase x))

-- Only a blocked first step of such a simplification requires a detour.
-- Either reduce the ambient support outright, or realize the requested
-- link while preserving the absent opposite facet and the vertex budget.
def H2 : Prop :=
  ∃ c : ℕ → ℕ, Computable c ∧
  ∀ (m : ℕ) (K : Finset (Finset ℕ)) (v : ℕ) (s σ τ : Finset ℕ),
    (K.biUnion id).card ≤ m → CombEquiv 4 K (sphere 4) →
    s.card = 5 → v ∉ s → (∀ f ∈ K, ¬ s ⊆ f) →
    σ.Nonempty → 1 < τ.card → Disjoint σ τ → σ.card + τ.card = 5 → σ ∪ τ ≠ s →
    (link K v).filter (fun f => σ ⊆ f) = τ.image (fun x => (σ ∪ τ).erase x) →
    (∀ f ∈ link K v, ¬ τ ⊆ f) → (∃ f ∈ K, τ ⊆ f) →
    let L := (link K v).filter (fun f => ¬ σ ⊆ f) ∪
      σ.image (fun y => (σ ∪ τ).erase y)
    Relation.ReflTransGen (fun A B : Finset (Finset ℕ) =>
      ∃ σ τ : Finset ℕ, σ.Nonempty ∧ 1 < τ.card ∧ Disjoint σ τ ∧
        σ.card + τ.card = 5 ∧ σ ∪ τ ≠ s ∧
        A.filter (fun f => σ ⊆ f) = τ.image (fun x => (σ ∪ τ).erase x) ∧
        (∀ f ∈ A, ¬ τ ⊆ f) ∧
        B = A.filter (fun f => ¬ σ ⊆ f) ∪ σ.image (fun y => (σ ∪ τ).erase y)) L (s.image (fun x => s.erase x)) →
    ∃ J, Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ c m ∧ (B.biUnion id).card ≤ c m ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K J ∧
      ((J.biUnion id).card < (K.biUnion id).card ∨
        ((J.biUnion id).card ≤ (K.biUnion id).card ∧ (∀ f ∈ J, ¬ s ⊆ f) ∧ link J v = L))

/-- Use the same three allowances throughout the descent. They are evaluated
once at five times the original list length, so no monotonicity of the two
unknown computable functions is assumed. -/
theorem main : H1 → H2 → OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1.H1 := by
  rintro ⟨b,hb,enter⟩ ⟨c,hc,detour⟩
  let budget := fun n : ℕ => n*5 + 6 + b (n*5) + c (n*5)
  have hmul : Computable (fun n : ℕ => n*5) :=
    Primrec.nat_mul.to_comp.comp Computable.id (Computable.const 5)
  have hbudget : Computable budget :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hmul (Computable.const 6)) (hb.comp hmul)) (hc.comp hmul)
  refine ⟨budget,hbudget,?_⟩
  intro L man yes
  let m := L.length * 5
  let d := budget L.length
  have md : m ≤ d := by unfold d budget m; omega
  have six : 6 ≤ d := by unfold d budget; omega
  have bd : b m ≤ d := by unfold d budget m; omega
  have cd : c m ≤ d := by unfold d budget m; omega
  have walk (k : ℕ) (K : Finset (Finset ℕ)) (hk : (K.biUnion id).card = k)
      (km : k ≤ m) (pos : CombEquiv 4 K (sphere 4)) :
      Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
      (A.biUnion id).card ≤ d ∧ (B.biUnion id).card ≤ d ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K (sphere 4) := by
    induction k using Nat.strong_induction_on generalizing K with
    | h k ih =>
      have small : (K.biUnion id).card ≤ m := hk.le.trans km
      by_cases doneK : Relabel (sphere 4) K
      · exact .symm _ _ (.rel _ _ ⟨sphere_bound.trans six,small.trans md,.inr doneK⟩)
      obtain ⟨A,v,s,le,path,cs,vs,away,route⟩ := enter m K small pos doneK
      have pa : CombEquiv 4 A (sphere 4) := .trans _ _ _ (.symm _ _ (unbound path)) pos
      obtain ⟨J,lt,remove⟩ := peel md cd detour cs vs route A rfl (le.trans small) pa away
      have back : CombEquiv 4 J (sphere 4) := .trans _ _ _ (.symm _ _ (unbound remove)) pa
      have jk : (J.biUnion id).card < k := lt.trans_le (le.trans hk.le)
      exact .trans _ _ _ (enlarge bd path)
        (.trans _ _ _ remove (ih _ jk J rfl (jk.le.trans km) back))
  have size : ((decode L).biUnion id).card ≤ m := vertex_input L man
  exact ⟨size.trans md,walk _ _ rfl size yes⟩

end OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1_H1_R1
