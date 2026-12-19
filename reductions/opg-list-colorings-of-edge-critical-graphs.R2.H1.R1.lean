import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R2

-- Credit: @GTXFerrari
namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R2_H1_R1
open OMA.S_opg_list_colorings_of_edge_critical_graphs SimpleGraph Finset
open scoped Classical

/-!
# Splitting a matching in a deletion coloring

Reserve a palette P of Δ − 1 colors. Color one class of G − e from outside P,
then try to put e back with another external color. The other classes can be
permuted into P if their combined deficit is less than Δ − 1. Consequently
every external color for e must be blocked by a touching edge of that class.
Choosing a class absent from one endpoint leaves at most one such blocker.
-/

section
variable {E : Type}

-- Cyclic relabeling from the parent reduction, with attribution in the source.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bef6554ced5485c9f0bd230c6202640afb09e60e/reductions/opg-list-colorings-of-edge-critical-graphs.R2.lean#L75 (via LTS Wiki)
private theorem relabel {k : ℕ} [NeZero k] (F : Finset E) (P : Finset ℕ)
    (hp : P.card = k) (L : E → Finset ℕ) (d : E → Fin k)
    (cost : (∑ e ∈ F, (P \ L e).card) < k) :
    ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, p i ∈ P) ∧
      ∀ e ∈ F, p (d e) ∈ L e := by
  let q : Fin k ≃ ↥P := (Fintype.equivFinOfCardEq (α := ↥P) (by simpa using hp)).symm
  let bad (e : E) := univ.filter (fun t : Fin k => (q (d e + t)).val ∉ L e)
  have size (e) : (bad e).card ≤ (P \ L e).card := by
    apply card_le_card_of_injOn (fun t => (q (d e + t)).val)
    · exact fun t ht => mem_sdiff.mpr ⟨(q _).property,(mem_filter.mp ht).2⟩
    · exact fun i _ j _ h => add_left_cancel (q.injective (Subtype.ext h))
  have small : (F.biUnion bad).card < k :=
    lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun e _ => size e))) cost
  obtain ⟨t,ht⟩ : ∃ t : Fin k, t ∉ F.biUnion bad := by
    by_contra! h
    have := card_le_card (show univ ⊆ F.biUnion bad from fun i _ => h i)
    rw [card_univ,Fintype.card_fin] at this
    omega
  refine ⟨fun i => (q (i+t)).val, fun _ _ h => add_right_cancel (q.injective (Subtype.ext h)),
    fun i => (q _).property,?_⟩
  intro e he
  by_contra hn
  exact ht (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
end

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Sym2 V → Finset ℕ)

private theorem missingClass (u v : V) (h : G.Adj u v) (d : Sym2 V → Fin G.maxDegree) :
    ∃ i, ∀ w, G.Adj u w → w ≠ v → d s(u,w) ≠ i := by
  let D := (G.neighborFinset u).erase v
  have hv := (G.mem_neighborFinset u v).mpr h
  have small : (D.image (fun w => d s(u,w))).card < (univ : Finset (Fin G.maxDegree)).card := by
    refine lt_of_le_of_lt card_image_le ?_
    rw [card_univ,Fintype.card_fin]
    exact (card_erase_lt_of_mem hv).trans_le
      ((G.card_neighborFinset_eq_degree u).le.trans (G.degree_le_maxDegree u))
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨i,fun w hw ne eq => hi (mem_image.mpr
    ⟨w,mem_erase.mpr ⟨ne,(G.mem_neighborFinset u w).mpr hw⟩,eq⟩)⟩

private theorem atLeastTwo (critical : ¬ EdgeColorable G G.maxDegree)
    (ne : ∃ e, e ∈ G.edgeSet) : 2 ≤ G.maxDegree := by
  obtain ⟨e,he⟩ := ne
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ab : G.Adj a b := he
    have pos : 0 < G.maxDegree := (card_pos.mpr
      (show (G.neighborFinset a).Nonempty from ⟨b,(G.mem_neighborFinset a b).mpr ab⟩)).trans_le
      ((G.card_neighborFinset_eq_degree a).le.trans (G.degree_le_maxDegree a))
    by_contra! lt
    apply critical
    refine ⟨fun _ => ⟨0,pos⟩,?_⟩
    intro u v w uv uw vw
    have pair : ({v,w} : Finset V) ⊆ G.neighborFinset u := by
      exact insert_subset_iff.mpr ⟨(G.mem_neighborFinset u v).mpr uv,
        singleton_subset_iff.mpr ((G.mem_neighborFinset u w).mpr uw)⟩
    have := (card_le_card pair).trans
      ((G.card_neighborFinset_eq_degree u).le.trans (G.degree_le_maxDegree u))
    rw [card_pair vw] at this
    omega

omit [Fintype V] [DecidableEq V] in
private theorem external {k : ℕ} (size : ∀ e ∈ G.edgeSet, (L e).card = k)
    (P : Finset ℕ) (hp : P.card + 1 = k) :
    ∃ r : Sym2 V → ℕ, ∀ e ∈ G.edgeSet, r e ∈ L e \ P := by
  have ex (e) (he : e ∈ G.edgeSet) : ∃ x, x ∈ L e \ P := by
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show P.card < (L e).card by rw [size e he,← hp]; omega)
    exact ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
  exact ⟨fun e => if he : e ∈ G.edgeSet then (ex e he).choose else 0,by
    intro e he
    simpa only [dif_pos he] using (ex e he).choose_spec⟩

/-- A class of a deletion coloring can be moved outside P. If the remaining
classes have small total deficit, any chosen external colors for the moved
class must block every external choice on the deleted edge. -/
theorem blocked {k : ℕ} (hk : 2 ≤ k)
    (bad : ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)
    (P : Finset ℕ) (hp : P.card + 1 = k) (e : Sym2 V)
    (d : Sym2 V → Fin k) (hd : IsProperEdgeColoring (G.deleteEdges {e}) d)
    (i : Fin k) (r : Sym2 V → ℕ) (hr : ∀ f ∈ G.edgeSet, r f ∈ L f \ P)
    (cost : (∑ f ∈ G.edgeFinset.filter (fun f => f ≠ e ∧ d f ≠ i), (P \ L f).card) < P.card)
    (x : ℕ) (hx : x ∈ L e \ P) :
    ∃ f ∈ G.edgeSet, f ≠ e ∧ d f = i ∧ (∃ z, z ∈ e ∧ z ∈ f) ∧ r f = x := by
  by_contra free
  let I := (univ : Finset (Fin k)).erase i
  let q : ↥I ≃ Fin P.card := Fintype.equivFinOfCardEq (by
    unfold I
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]
    omega)
  have pos : 0 < P.card := by omega
  let : NeZero P.card := ⟨pos.ne'⟩
  let t (f : Sym2 V) := if h : d f ≠ i then q ⟨d f,mem_erase.mpr ⟨h,mem_univ _⟩⟩ else 0
  obtain ⟨p,inj,mem,ok⟩ := relabel _ P rfl L t cost
  let a (f) := if d f = i then r f else p (t f)
  have avoid (f) (hf : f ∈ G.edgeSet) (ne : f ≠ e) (h : ∃ z, z ∈ e ∧ z ∈ f) :
      a f ≠ x := by
    unfold a
    split
    · next hfi => exact fun eq => free ⟨f,hf,ne,hfi,h,eq⟩
    · exact fun eq => (mem_sdiff.mp hx).2 (eq ▸ mem _)
  have separate (f g) (hf : f ∈ G.edgeSet) (hg : g ∈ G.edgeSet) (ne : d f ≠ d g) :
      a f ≠ a g := by
    unfold a
    split <;> split
    · next h j => exact (ne (h.trans j.symm)).elim
    · exact fun eq => (mem_sdiff.mp (hr f hf)).2 (eq.symm ▸ mem _)
    · exact fun eq => (mem_sdiff.mp (hr g hg)).2 (eq ▸ mem _)
    · next h j =>
      intro eq
      have ht := inj eq
      simp only [t,dif_pos h,dif_pos j] at ht
      exact ne (congrArg Subtype.val (q.injective ht))
  apply bad
  let c (f) := if f = e then x else a f
  refine ⟨c,?_,?_⟩
  · intro u v w uv uw vw
    have ne : s(u,v) ≠ s(u,w) := by
      intro eq
      rcases Sym2.eq_iff.mp eq with h|h
      · exact vw h.2
      · exact uw.ne h.1
    have touch (z : V) : u ∈ s(u,z) := Sym2.mem_iff.mpr (.inl rfl)
    have adj (v) (h : G.Adj u v) (n : s(u,v) ≠ e) : (G.deleteEdges {e}).Adj u v :=
      deleteEdges_adj.mpr ⟨h,fun a => n (Set.mem_singleton_iff.mp a)⟩
    unfold c
    split <;> split
    · next h j => exact (ne (h.trans j.symm)).elim
    · next h j => exact (avoid _ uw j ⟨u,h ▸ touch v,touch w⟩).symm
    · next h j => exact avoid _ uv h ⟨u,j ▸ touch w,touch v⟩
    · next h j => exact separate _ _ uv uw (hd u v w (adj v uv h) (adj w uw j) vw)
  · intro f hf
    unfold c
    split
    · next h => exact h.symm ▸ (mem_sdiff.mp hx).1
    · next h =>
      unfold a
      split
      · exact (mem_sdiff.mp (hr _ hf)).1
      · next j => exact ok _ (mem_filter.mpr ⟨mem_edgeFinset.mpr hf,h,j⟩)

/-- If one endpoint lacks the chosen class, only the other can block. -/
theorem forced {k : ℕ} (hk : 2 ≤ k)
    (bad : ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)
    (P : Finset ℕ) (hp : P.card + 1 = k) (u v : V)
    (d : Sym2 V → Fin k) (hd : IsProperEdgeColoring (G.deleteEdges {s(u,v)}) d)
    (i : Fin k) (miss : ∀ w, G.Adj u w → w ≠ v → d s(u,w) ≠ i)
    (r : Sym2 V → ℕ) (hr : ∀ f ∈ G.edgeSet, r f ∈ L f \ P)
    (cost : (∑ f ∈ G.edgeFinset.filter (fun f => f ≠ s(u,v) ∧ d f ≠ i),
      (P \ L f).card) < P.card)
    (x : ℕ) (hx : x ∈ L s(u,v) \ P) :
    ∃ w, G.Adj v w ∧ w ≠ u ∧ d s(v,w) = i ∧ r s(v,w) = x := by
  obtain ⟨f,hf,ne,hi,⟨z,hz,hzf⟩,eq⟩ := blocked G L hk bad P hp s(u,v) d hd i r hr cost x hx
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hzf
  rcases Sym2.mem_iff.mp hz with rfl|rfl
  · exact (miss w hf (fun h => ne (h ▸ rfl)) hi).elim
  · exact ⟨w,hf,fun h => ne (h ▸ Sym2.eq_swap),hi,eq⟩

/-- For a deficient edge every class missing at one endpoint leaves at least
|P| units of deficit on the remaining edges, even after removing that class. -/
theorem residualCost {k : ℕ} (hk : 2 ≤ k)
    (size : ∀ e ∈ G.edgeSet, (L e).card = k)
    (bad : ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)
    (P : Finset ℕ) (hp : P.card + 1 = k) (u v : V) (uv : G.Adj u v)
    (deficit : ¬ P ⊆ L s(u,v))
    (d : Sym2 V → Fin k) (hd : IsProperEdgeColoring (G.deleteEdges {s(u,v)}) d)
    (i : Fin k) (miss : ∀ w, G.Adj u w → w ≠ v → d s(u,w) ≠ i) :
    P.card ≤ ∑ f ∈ G.edgeFinset.filter (fun f => f ≠ s(u,v) ∧ d f ≠ i), (P \ L f).card := by
  by_contra! small
  obtain ⟨r,hr⟩ := external G L size P hp
  have only : (L s(u,v) \ P).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    have hit := forced G L hk bad P hp u v d hd i miss r hr small
    obtain ⟨a,ha,na,ia,ra⟩ := hit x hx
    obtain ⟨b,hb,nb,ib,rb⟩ := hit y hy
    have adj (z) (hz : G.Adj v z) (nz : z ≠ u) : (G.deleteEdges {s(u,v)}).Adj v z := by
      refine deleteEdges_adj.mpr ⟨hz,?_⟩
      rw [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun t => uv.ne t.1.symm) (fun t => nz t.2)
    have ab : a = b := by
      by_contra ne
      exact hd v a b (adj a ha na) (adj b hb nb) ne (ia.trans ib.symm)
    exact ra.symm.trans (ab ▸ rb)
  have non := card_pos.mpr (sdiff_nonempty.mpr deficit)
  have h₁ := card_sdiff_add_card_inter P (L s(u,v))
  have h₂ := card_sdiff_add_card_inter (L s(u,v)) P
  rw [inter_comm,size _ uv] at h₂
  omega

/-- With Δ − 1 common colors, every class in every deletion coloring
meets the deleted edge on an edge having exactly the same list. -/
theorem saturation (hk : 2 ≤ G.maxDegree)
    (size : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (bad : ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)
    (P : Finset ℕ) (hp : P.card + 1 = G.maxDegree) (core : ∀ e ∈ G.edgeSet, P ⊆ L e)
    (e : Sym2 V) (he : e ∈ G.edgeSet)
    (d : Sym2 V → Fin G.maxDegree) (hd : IsProperEdgeColoring (G.deleteEdges {e}) d)
    (i : Fin G.maxDegree) :
    ∃ f ∈ G.edgeSet, f ≠ e ∧ d f = i ∧ (∃ z, z ∈ e ∧ z ∈ f) ∧ L f = L e := by
  obtain ⟨r,hr⟩ := external G L size P hp
  have eq (f) (hf : f ∈ G.edgeSet) : L f = insert (r f) P := by
    obtain ⟨mem,nmem⟩ := mem_sdiff.mp (hr f hf)
    exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem,core f hf⟩)
      (by rw [card_insert_of_notMem nmem,size f hf,hp])).symm
  have low : (∑ f ∈ G.edgeFinset.filter (fun f => f ≠ e ∧ d f ≠ i), (P \ L f).card)
      < P.card := by
    rw [sum_eq_zero (fun f hf => by
      rw [sdiff_eq_empty_iff_subset.mpr (core f (mem_edgeFinset.mp (mem_filter.mp hf).1)),
        card_empty])]
    omega
  obtain ⟨f,hf,n,hi,t,h⟩ := blocked G L hk bad P hp e d hd i r hr low _ (hr e he)
  exact ⟨f,hf,n,hi,t,by rw [eq f hf,eq e he,h]⟩

omit [DecidableEq V] in
/-- A nonconstant labelling of the edges of a critical graph has a mixed
vertex. Otherwise two deletion colorings patch across the partition. -/
theorem mixedVertex (critical : ¬ EdgeColorable G G.maxDegree)
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (diff : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f) :
    ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ L s(u,v) ≠ L s(u,w) := by
  push Not at diff
  obtain ⟨a,ha,b,hb,ne⟩ := diff
  obtain ⟨c,hc⟩ := del a ha
  obtain ⟨d,hd⟩ := del b hb
  by_contra! same
  apply critical
  let g (f) := if L f = L a then d f else c f
  refine ⟨g,?_⟩
  intro u v w uv uw vw
  have adj (z) (h : G.Adj u z) (e) (n : L s(u,z) ≠ L e) : (G.deleteEdges {e}).Adj u z :=
    deleteEdges_adj.mpr ⟨h,fun he => n (congrArg L (Set.mem_singleton_iff.mp he))⟩
  have eq := same u v w uv uw
  unfold g
  rw [eq]
  split
  · next h =>
    exact hd u v w (adj v uv b (by rw [eq,h]; exact ne))
      (adj w uw b (by rw [h]; exact ne)) vw
  · next h => exact hc u v w (adj v uv a (by rw [eq]; exact h)) (adj w uw a h) vw

private theorem repeated
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (sat : ∀ e ∈ G.edgeSet, ∀ d : Sym2 V → Fin G.maxDegree,
      IsProperEdgeColoring (G.deleteEdges {e}) d → ∀ i : Fin G.maxDegree,
      ∃ f ∈ G.edgeSet, f ≠ e ∧ d f = i ∧ (∃ z, z ∈ e ∧ z ∈ f) ∧ L f = L e)
    (v u : V) (vu : G.Adj v u) :
    ∃ w, G.Adj v w ∧ w ≠ u ∧ L s(v,w) = L s(v,u) := by
  obtain ⟨d,hd⟩ := del s(v,u) vu
  obtain ⟨i,miss⟩ := missingClass G u v vu.symm d
  obtain ⟨f,hf,ne,hi,⟨z,hz,hzf⟩,eq⟩ := sat s(v,u) vu d hd i
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hzf
  rcases Sym2.mem_iff.mp hz with rfl|rfl
  · exact ⟨w,hf,fun h => ne (h ▸ rfl),eq⟩
  · exact (miss w hf (fun h => ne (h ▸ Sym2.eq_swap)) hi).elim

/-- At any vertex with two incident list types, each of the two must
occur at least twice. In particular the common-core case works up to Δ=3. -/
theorem mixedDegree
    (rep : ∀ v u, G.Adj v u → ∃ w, G.Adj v w ∧ w ≠ u ∧ L s(v,w) = L s(v,u))
    (u v w : V) (uv : G.Adj u v) (uw : G.Adj u w)
    (ne : L s(u,v) ≠ L s(u,w)) : 4 ≤ G.degree u := by
  obtain ⟨a,ha,na,ea⟩ := rep u v uv
  obtain ⟨b,hb,nb,eb⟩ := rep u w uw
  have dis : Disjoint ({a,v} : Finset V) {b,w} := by
    refine disjoint_left.mpr ?_
    intro z hv hw
    have ez : L s(u,z) = L s(u,v) := by
      rcases mem_insert.mp hv with rfl|h
      · exact ea
      · rw [mem_singleton.mp h]
    apply ne
    rw [← ez]
    rcases mem_insert.mp hw with rfl|h
    · exact eb
    · rw [mem_singleton.mp h]
  have sub : ({a,v} ∪ {b,w} : Finset V) ⊆ G.neighborFinset u := by
    simp only [union_subset_iff,insert_subset_iff,singleton_subset_iff,mem_neighborFinset]
    exact ⟨⟨ha,uv⟩,hb,uw⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_pair na,card_pair nb,
    card_neighborFinset_eq_degree] at le
  exact le

/-- Mohar's conclusion for a shared core through maximum degree three. -/
theorem commonCoreThroughThree (small : G.maxDegree ≤ 3)
    (critical : ¬ EdgeColorable G G.maxDegree)
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (size : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (P : Finset ℕ) (hp : P.card + 1 = G.maxDegree) (core : ∀ e ∈ G.edgeSet, P ⊆ L e)
    (diff : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e := by
  obtain ⟨u,v,w,uv,uw,ne⟩ := mixedVertex G L critical del diff
  have hk := atLeastTwo G critical ⟨s(u,v),uv⟩
  by_contra bad
  have rep := repeated G L del (saturation G L hk size bad P hp core)
  have h := (mixedDegree G L rep u v w uv uw ne).trans ((G.degree_le_maxDegree u).trans small)
  exact (by decide : ¬ (4 : ℕ) ≤ 3) h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Only one color per edge can fall outside the reference list. Identifying
all outside colors preserves each list size and any solution lifts. -/
theorem compress {k : ℕ} (size : ∀ e ∈ G.edgeSet, (L e).card = k)
    (p : Sym2 V) (hp : p ∈ G.edgeSet) (near : ∀ e ∈ G.edgeSet, (L e \ L p).card ≤ 1)
    (diff : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f)
    (bad : ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e) :
    ∃ (F : Finset ℕ) (K : Sym2 V → Finset ℕ), F.card = k + 1 ∧
      (∀ e ∈ G.edgeSet, (K e).card = k) ∧ (∀ e ∈ G.edgeSet, K e ⊆ F) ∧
      (¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, K e = K f) ∧
      ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ K e := by
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (L p)
  let q (x) := if x ∈ L p then x else z
  let K (e) := (L e).image q
  have ks (e) (he : e ∈ G.edgeSet) : (K e).card = k := by
    refine (card_image_of_injOn ?_).trans (size e he)
    intro x hx y hy eq
    by_cases a : x ∈ L p <;> by_cases b : y ∈ L p <;> simp only [q,a,b,ite_true,ite_false] at eq
    · exact eq
    · exact (hz (eq ▸ a)).elim
    · exact (hz (eq.symm ▸ b)).elim
    · exact card_le_one.mp (near e he) x (mem_sdiff.mpr ⟨hx,a⟩) y (mem_sdiff.mpr ⟨hy,b⟩)
  refine ⟨insert z (L p),K,by rw [card_insert_of_notMem hz,size p hp],ks,?_,?_,?_⟩
  · intro e _ y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    unfold q
    split
    · next h => exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  · intro same
    have no : z ∉ K p := by
      intro h
      obtain ⟨x,hx,eq⟩ := mem_image.mp h
      rw [show q x = x from if_pos hx] at eq
      exact hz (eq ▸ hx)
    have equal (e) (he : e ∈ G.edgeSet) : L e = L p := by
      refine eq_of_subset_of_card_le ?_ (by rw [size e he,size p hp])
      intro x hx
      by_contra hn
      apply no
      rw [← same e he p hp]
      exact mem_image.mpr ⟨x,hx,if_neg hn⟩
    exact diff (fun e he f hf => (equal e he).trans (equal f hf).symm)
  · rintro ⟨c,proper,ok⟩
    have pre (e) (he : e ∈ G.edgeSet) : ∃ x ∈ L e, q x = c e := mem_image.mp (ok e he)
    choose! r hr eq using pre
    apply bad
    refine ⟨r,?_,hr⟩
    intro u v w uv uw vw h
    exact proper u v w uv uw vw ((eq _ uv).symm.trans ((congrArg q h).trans (eq _ uw)))

/-- On Δ + 1 colors, a palette of size Δ − 1 is either common to all
lists, or at least Δ edges omit one of its colors. -/
theorem pairBound (hk : 2 ≤ G.maxDegree)
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (size : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (bad : ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)
    (F : Finset ℕ) (hF : F.card = G.maxDegree + 1) (sub : ∀ e ∈ G.edgeSet, L e ⊆ F)
    (P : Finset ℕ) (hp : P.card + 1 = G.maxDegree) (ps : P ⊆ F)
    (deficit : ¬ ∀ e ∈ G.edgeSet, P ⊆ L e) :
    G.maxDegree ≤ (G.edgeFinset.filter (fun f => ¬ P ⊆ L f)).card := by
  push Not at deficit
  obtain ⟨e,he,hn⟩ := deficit
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨d,hd⟩ := del _ he
    obtain ⟨i,miss⟩ := missingClass G u v he d
    have low := residualCost G L hk size bad P hp u v he hn d hd i miss
    let S := G.edgeFinset.filter (fun f => f ≠ s(u,v) ∧ d f ≠ i)
    let T := G.edgeFinset.filter (fun f => ¬ P ⊆ L f)
    have upper (f) (hf : f ∈ S) : (P \ L f).card ≤ if ¬ P ⊆ L f then 1 else 0 := by
      have h := mem_edgeFinset.mp (mem_filter.mp hf).1
      split
      · refine (card_le_card (show P \ L f ⊆ F \ L f from fun x hx => ?_)).trans ?_
        · exact mem_sdiff.mpr ⟨ps (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
        · rw [card_sdiff_of_subset (sub f h),hF,size f h]
          omega
      · next n =>
        rw [sdiff_eq_empty_iff_subset.mpr (not_not.mp n),card_empty]
    have many : P.card ≤ (S.filter (fun f => ¬ P ⊆ L f)).card := by
      simpa only [sum_boole,Nat.cast_id] using low.trans (sum_le_sum upper)
    have smaller : S.filter (fun f => ¬ P ⊆ L f) ⊆ T.erase s(u,v) := by
      intro f hf
      obtain ⟨hs,hp'⟩ := mem_filter.mp hf
      obtain ⟨h,n,_⟩ := mem_filter.mp hs
      exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨h,hp'⟩⟩
    have lt := (many.trans (card_le_card smaller)).trans_lt
      (card_erase_lt_of_mem (show s(u,v) ∈ T from mem_filter.mpr ⟨mem_edgeFinset.mpr he,hn⟩))
    rw [← hp]
    exact lt

end

/-- Two list types inside Δ + 1 colors. A mixed vertex has degree at least
four, and each deletion class must touch the deleted edge on its own type. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ (F : Finset ℕ) (L : Sym2 V → Finset ℕ), F.card = G.maxDegree + 1 →
    (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) → (∀ e ∈ G.edgeSet, L e ⊆ F) →
    (∃ P : Finset ℕ, P.card + 1 = G.maxDegree ∧ ∀ e ∈ G.edgeSet, P ⊆ L e) →
    4 ≤ G.maxDegree →
    (∃ u v w, G.Adj u v ∧ G.Adj u w ∧ L s(u,v) ≠ L s(u,w)) →
    (∀ u v w, G.Adj u v → G.Adj u w → L s(u,v) ≠ L s(u,w) → 4 ≤ G.degree u) →
    (∀ e ∈ G.edgeSet, ∀ d : Sym2 V → Fin G.maxDegree,
      IsProperEdgeColoring (G.deleteEdges {e}) d → ∀ i : Fin G.maxDegree,
      ∃ f ∈ G.edgeSet, f ≠ e ∧ d f = i ∧ (∃ z, z ∈ e ∧ z ∈ f) ∧ L f = L e) →
    (∀ p ∈ G.edgeSet, let T := G.edgeFinset.filter (fun e => L e ≠ L p)
      G.maxDegree < T.card ∧ ∀ M : Finset (Sym2 V), M ⊆ T →
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∃ v, v ∈ e ∧ v ∈ f) →
        G.maxDegree + M.card ≤ T.card) →
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

/-- At least three list types. Every pair of types leaves at least Δ edges
of other types. Even after a suitable color class is removed, the palette
deficit away from a deficient edge is at least Δ − 1. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ (F : Finset ℕ) (L : Sym2 V → Finset ℕ), F.card = G.maxDegree + 1 →
    (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) → (∀ e ∈ G.edgeSet, L e ⊆ F) →
    (∀ P : Finset ℕ, P.card + 1 = G.maxDegree → P ⊆ F →
      G.maxDegree ≤ (G.edgeFinset.filter (fun f => ¬ P ⊆ L f)).card) →
    (∀ P : Finset ℕ, P.card + 1 = G.maxDegree →
      ∀ u v, G.Adj u v → ¬ P ⊆ L s(u,v) → ∀ d : Sym2 V → Fin G.maxDegree,
      IsProperEdgeColoring (G.deleteEdges {s(u,v)}) d → ∀ i : Fin G.maxDegree,
      (∀ w, G.Adj u w → w ≠ v → d s(u,w) ≠ i) →
      P.card ≤ ∑ f ∈ G.edgeFinset.filter (fun f => f ≠ s(u,v) ∧ d f ≠ i), (P \ L f).card) →
    (∀ p ∈ G.edgeSet, let T := G.edgeFinset.filter (fun e => L e ≠ L p)
      G.maxDegree < T.card ∧ ∀ M : Finset (Sym2 V), M ⊆ T →
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∃ v, v ∈ e ∧ v ∈ f) →
        G.maxDegree + M.card ≤ T.card) →
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R2.H1 := by
  intro two many V _ _ G _ critical del L size near bound
  obtain ⟨p,hp,close⟩ := near
  have hk := atLeastTwo G critical ⟨p,hp⟩
  have diff : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f := by
    intro same
    obtain ⟨e,he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (bound p hp close).1)
    obtain ⟨m,n⟩ := mem_filter.mp he
    exact n (same e (mem_edgeFinset.mp m) p hp)
  by_contra bad
  obtain ⟨F,K,hF,ks,sub,kd,kb⟩ := compress G L size p hp close diff bad
  have keep (a) (ha : a ∈ G.edgeSet) :=
    let h : ∀ e ∈ G.edgeSet, (K e \ K a).card ≤ 1 := by
      intro e he
      refine (card_le_card (show K e \ K a ⊆ F \ K a from fun x hx =>
        mem_sdiff.mpr ⟨sub e he (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)).trans ?_
      rw [card_sdiff_of_subset (sub a ha),hF,ks a ha]
      omega
    And.intro (OMA.R_opg_list_colorings_of_edge_critical_graphs_R2.oneChange
      G K del ks kb kd a ha h) (OMA.R_opg_list_colorings_of_edge_critical_graphs_R2.matchBound
      G K del ks kb kd a ha h)
  apply kb
  by_cases core : ∃ P : Finset ℕ, P.card + 1 = G.maxDegree ∧ ∀ e ∈ G.edgeSet, P ⊆ K e
  · obtain ⟨P,hP,h⟩ := core
    by_cases small : G.maxDegree ≤ 3
    · exact commonCoreThroughThree G K small critical del ks P hP h kd
    have sat := saturation G K hk ks kb P hP h
    exact two V G critical del F K hF ks sub ⟨P,hP,h⟩ (by omega) (mixedVertex G K critical del kd)
      (mixedDegree G K (repeated G K del sat)) sat keep
  · refine many V G critical del F K hF ks sub ?_ (residualCost G K hk ks kb) keep
    intro P hP ps
    exact pairBound G K hk del ks kb F hF sub P hP ps (fun h => core ⟨P,hP,h⟩)

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R2_H1_R1
