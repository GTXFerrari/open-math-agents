import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H2_R1

-- Reduction opg-arc-disjoint-out-branching-and-in-branching.R1.H2.R1.H1.R1 of step opg-arc-disjoint-out-branching-and-in-branching.R1.H2.R1.H1
-- Credit: @GTXFerrari

namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H2_R1_H1_R1

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching
open OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1
open Relation

/-- Outward tree question. At some boundary head, find many exterior
predecessors reachable in the tree without passing through that head. -/
def H1 : Prop := ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w m : ℕ) (label : V → ZMod m),
  k ≤ w → 4 ≤ m → w ≤ m → Even m → (∀ x y, D.Adj x y → label y = label x + 1) →
  (∀ x, w ≤ {y | D.Adj x y}.ncard ∧ {y | D.Adj x y}.ncard ≤ w + 1) →
  (∀ x, w ≤ {y | D.Adj y x}.ncard ∧ {y | D.Adj y x}.ncard ≤ w + 1) →
  (∀ x, {y | D.Adj x y}.ncard + {y | D.Adj y x}.ncard ≤ 2 * w + 1) →
  IsArcStrong D w →
  (∀ x, ∃ B C, IsOutBranching D x B ∧ IsInBranching D x C ∧ Disjoint B C) →
  ∀ (u : V) (B C : Set (V × V)), IsOutBranching D u B → IsInBranching D u C → Disjoint B C →
  let reach (A : Set (V × V)) := {x | Relation.ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ A) u x}
  let R := reach B
  (∀ A I, IsOutBranching D u A → IsInBranching D u I → Disjoint A I →
    (reach A).ncard ≤ R.ncard) →
  (∀ j, w ≤ {x | label x = j ∧ x ∉ R}.ncard) →
  ∃ x y, x ∈ R ∧ y ∉ R ∧ D.Adj x y ∧
    w / 2 ≤ {z | z ∉ R ∧ D.Adj z y ∧
      ReflTransGen (fun a b => (a,b) ∈ B ∧ b ≠ y) u z}.ncard

/-- Return cut question. Bound the number of disjoint exterior regions
with a single residual exit into a common boundary head. Each such
region must spend at least w - 1 outward tree arcs on its cut. -/
def H2 : Prop := ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w m : ℕ) (label : V → ZMod m),
  k ≤ w → 4 ≤ m → w ≤ m → Even m → (∀ x y, D.Adj x y → label y = label x + 1) →
  (∀ x, w ≤ {y | D.Adj x y}.ncard ∧ {y | D.Adj x y}.ncard ≤ w + 1) →
  (∀ x, w ≤ {y | D.Adj y x}.ncard ∧ {y | D.Adj y x}.ncard ≤ w + 1) →
  (∀ x, {y | D.Adj x y}.ncard + {y | D.Adj y x}.ncard ≤ 2 * w + 1) →
  IsArcStrong D w →
  (∀ x, ∃ B C, IsOutBranching D x B ∧ IsInBranching D x C ∧ Disjoint B C) →
  ∀ (u : V) (B C : Set (V × V)), IsOutBranching D u B → IsInBranching D u C → Disjoint B C →
  let reach (A : Set (V × V)) := {x | Relation.ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ A) u x}
  let R := reach B
  (∀ A I, IsOutBranching D u A → IsInBranching D u I → Disjoint A I →
    (reach A).ncard ≤ R.ncard) →
  (∀ j, w ≤ {x | label x = j ∧ x ∉ R}.ncard) →
  ∀ x y, x ∈ R → y ∉ R → D.Adj x y →
  ∀ (I : Set V) (T : V → Set V),
    (∀ z ∈ I, z ∈ T z ∧ T z ⊆ Rᶜ ∧ y ∉ T z ∧ (z,y) ∈ C ∧
      (∀ a ∈ T z, ∀ b ∉ T z, D.Adj a b → (a,b) ∈ B ∨ (a = z ∧ b = y)) ∧
      w - 1 ≤ {e : V × V | e.1 ∈ T z ∧ e.2 ∉ T z ∧ e ∈ B}.ncard) →
    (∀ z ∈ I, ∀ t ∈ I, z ≠ t → Disjoint (T z) (T t)) → I.ncard < w / 2

section

variable {V : Type} {D : Digraph V} {u x y z : V} {B C : Set (V × V)}

lemma avoid_return {r : V → V → Prop} (h : ReflTransGen r x y) :
    ReflTransGen (fun a b => r a b ∧ b ≠ x) x y := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    by_cases hb : b = x
    · subst b; exact .refl
    exact ih.tail ⟨e,hb⟩

lemma redirect {r s : V → V → Prop} (h : ReflTransGen r x u)
    (hz : ReflTransGen s z u) (sub : ∀ a b, r a b → a ≠ z → s a b) :
    ReflTransGen s x u := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b e _ ih =>
    by_cases ha : a = z
    · rwa [ha]
    exact ih.head (sub _ _ e ha)

lemma return_path (hc : IsInBranching D u C) (hbc : Disjoint B C) (t : V) :
    ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) t u :=
  ReflTransGen.mono (r := fun a b => (a,b) ∈ C)
    (fun _ _ he => ⟨hc.1 _ he, fun hb => Set.disjoint_left.mp hbc hb he⟩) _ _ (hc.2.2.2 t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8e89bbc08bd28b8adc3236129a870574c55a667a/reductions/opg-arc-disjoint-out-branching-and-in-branching.R1.lean#L11-L74 (via LTS Wiki)
/-- A new parent accessible without visiting y can replace its original
parent, provided the new arc is dispensable on the return to u. -/
lemma exchange (hb : IsOutBranching D u B) (hc : IsInBranching D u C)
    (hbc : Disjoint B C) (hyz : D.Adj z y)
    (hz : ReflTransGen (fun a b => (a,b) ∈ B ∧ b ≠ y) u z)
    (back : ReflTransGen (fun a b => (D.Adj a b ∧ (a,b) ∉ B) ∧ ¬ (a = z ∧ b = y)) z u) :
    ∃ A I, IsOutBranching D u A ∧ IsInBranching D u I ∧ Disjoint A I ∧
      ∀ a b, (a,b) ∈ A → ((a,b) ∈ B ∧ b ≠ y) ∨ (a = z ∧ b = y) := by
  let F : Set (V × V) := {e | (e ∈ B ∧ e.2 ≠ y) ∨ (e.1 = z ∧ e.2 = y)}
  let G : Set (V × V) := {e | (D.Adj e.1 e.2 ∧ e ∉ B) ∧ ¬ (e.1 = z ∧ e.2 = y)}
  have fsub (e : V × V) (he : e ∈ F) : D.Adj e.1 e.2 := by
    rcases he with he|⟨ha,hb'⟩
    · exact hb.1 _ he.1
    rwa [ha,hb']
  have hy : ReflTransGen (fun a b => (a,b) ∈ F) u y := by
    have h := ReflTransGen.mono (p := fun a b => (a,b) ∈ F)
      (r := fun a b => (a,b) ∈ B ∧ b ≠ y) (fun _ _ e => Or.inl e) _ _ hz
    exact h.tail (Or.inr ⟨rfl,rfl⟩)
  have fr (t : V) : ReflTransGen (fun a b => (a,b) ∈ F) u t := by
    induction hb.2.2.2 t with
    | refl => exact .refl
    | @tail a b _ e ih =>
      by_cases h : b = y
      · rwa [h]
      exact ih.tail (Or.inl ⟨e,h⟩)
  have gr (t : V) : ReflTransGen (fun a b => (a,b) ∈ G) t u :=
    redirect (return_path hc hbc t) back (fun _ _ e ne => ⟨e, fun h => ne h.1⟩)
  obtain ⟨A,hA,hout⟩ := liftOut D u F fsub fr
  obtain ⟨I,hI,hin⟩ := liftIn D u G (fun _ h => h.1.1) gr
  refine ⟨A,I,hout,hin,Set.disjoint_left.mpr ?_, fun a b e => hA e⟩
  intro e he hi
  rcases hA he with hp|hp
  · exact (hI hi).1.2 hp.1
  exact (hI hi).2 hp

lemma blocked [Fintype V] (hb : IsOutBranching D u B) (hc : IsInBranching D u C)
    (hbc : Disjoint B C)
    (mx : ∀ A I, IsOutBranching D u A → IsInBranching D u I → Disjoint A I →
      {t | ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ A) u t}.ncard ≤
      {t | ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u t}.ncard)
    (hx : ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u x)
    (hy : ¬ ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u y) (hxy : D.Adj x y)
    (hz : ¬ ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u z)
    (hzy : D.Adj z y) (ht : ReflTransGen (fun a b => (a,b) ∈ B ∧ b ≠ y) u z) :
    ¬ ReflTransGen (fun a b => (D.Adj a b ∧ (a,b) ∉ B) ∧ ¬ (a = z ∧ b = y)) z u := by
  intro back
  obtain ⟨A,I,hA,hI,hAI,sub⟩ := exchange hb hc hbc hzy ht back
  have keep (t : V) (h : ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u t) :
      ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ A) u t := by
    induction h with
    | refl => exact .refl
    | @tail a b h e ih =>
      refine ih.tail ⟨e.1,fun he => ?_⟩
      rcases sub a b he with h'|⟨rfl,_⟩
      · exact e.2 h'.1
      exact hz h
  have fresh : (x,y) ∉ A := by
    intro he
    rcases sub x y he with h|⟨rfl,_⟩
    · exact h.2 rfl
    exact hz hx
  exact (mx A I hA hI hAI).not_gt
    (Set.ncard_lt_ncard ⟨fun t h => keep t h, fun he => hy (he (a := y)
      ((keep x hx).tail ⟨hxy,fresh⟩))⟩)

lemma cut_cost [Fintype V] {w : ℕ} (hs : IsArcStrong D w)
    {T : Set V} (hz : z ∈ T) (hy : y ∉ T)
    (close : ∀ a ∈ T, ∀ b ∉ T, D.Adj a b → (a,b) ∈ B ∨ (a = z ∧ b = y)) :
    w - 1 ≤ {e : V × V | e.1 ∈ T ∧ e.2 ∉ T ∧ e ∈ B}.ncard := by
  classical
  let K := {e : V × V | e.1 ∈ T ∧ e.2 ∉ T ∧ e ∈ B}
  let X : Set (V × V) := insert (z,y) K
  have hw : w ≤ X.ncard := by
    by_contra! small
    rw [Set.ncard_eq_toFinset_card X] at small
    have h := hs _ small z y
    suffices ∀ t, ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉
      (X.toFinite.toFinset : Finset (V × V))) z t → t ∈ T from hy (this y h)
    intro t path
    induction path with
    | refl => exact hz
    | @tail a b _ e ih =>
      by_contra hb
      apply e.2
      change (a,b) ∈ (X.toFinite.toFinset : Finset (V × V))
      rw [Set.Finite.mem_toFinset]
      rcases close a ih b hb e.1 with he|⟨rfl,rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨ih,hb,he⟩
      exact Set.mem_insert _ _
  have hi := Set.ncard_insert_le (z,y) K
  change w ≤ (insert (z,y) K).ncard at hw
  change w - 1 ≤ K.ncard
  omega

/-- For a fixed head y, different indispensable arcs entering y
give disjoint regions, even if cycles occur elsewhere. -/
lemma regions [Fintype V] {w : ℕ} (hs : IsArcStrong D w)
    (hc : IsInBranching D u C) (hbc : Disjoint B C)
    (I : Set V)
    (ext : ∀ z ∈ I, ¬ ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u z)
    (fail : ∀ z ∈ I,
      ¬ ReflTransGen (fun a b => (D.Adj a b ∧ (a,b) ∉ B) ∧ ¬ (a = z ∧ b = y)) z u) :
    ∃ T : V → Set V,
    (∀ z ∈ I, z ∈ T z ∧ T z ⊆ {t | ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u t}ᶜ ∧
      y ∉ T z ∧ (z,y) ∈ C ∧
      (∀ a ∈ T z, ∀ b ∉ T z, D.Adj a b → (a,b) ∈ B ∨ (a = z ∧ b = y)) ∧
      w - 1 ≤ {e : V × V | e.1 ∈ T z ∧ e.2 ∉ T z ∧ e ∈ B}.ncard) ∧
    (∀ z ∈ I, ∀ t ∈ I, z ≠ t → Disjoint (T z) (T t)) := by
  let F := fun a b => D.Adj a b ∧ (a,b) ∉ B
  let T (z : V) := {b | ReflTransGen (fun a b => F a b ∧ ¬ (a = z ∧ b = y)) z b}
  have noY (z) (hz : z ∈ I) : y ∉ T z := by
    intro h
    apply fail z hz
    have path : ReflTransGen (fun a b => F a b ∧ b ≠ y) y u :=
      avoid_return (return_path hc hbc y)
    exact ReflTransGen.trans h (ReflTransGen.mono
      (r := fun a b => F a b ∧ b ≠ y)
      (fun _ _ e => ⟨e.1, fun h' => e.2 h'.2⟩) _ _ path)
  have enter (z) (hz : z ∈ I) : (z,y) ∈ C := by
    by_contra he
    apply fail z hz
    refine ReflTransGen.mono (r := fun a b => (a,b) ∈ C) ?_ _ _ (hc.2.2.2 z)
    intro a b h
    exact ⟨⟨hc.1 _ h, fun e => Set.disjoint_left.mp hbc e h⟩, by
      rintro ⟨rfl,rfl⟩
      exact he h⟩
  have close (z) : ∀ a ∈ T z, ∀ b ∉ T z, D.Adj a b → (a,b) ∈ B ∨ (a = z ∧ b = y) := by
    intro a ha b hb hab
    by_contra h
    exact hb (ReflTransGen.tail ha ⟨⟨hab,(not_or.mp h).1⟩,(not_or.mp h).2⟩)
  have keep (z a b) (ha : a ∈ T z) (e : F a b) (hn : b ≠ y) : b ∈ T z :=
    ReflTransGen.tail ha ⟨e, fun h => hn h.2⟩
  refine ⟨T, ?_, ?_⟩
  · intro z hz
    have hself : z ∈ T z := ReflTransGen.refl
    refine ⟨hself,?_,noY z hz,enter z hz,close z,cut_cost hs hself (noY z hz) (close z)⟩
    intro t ht
    change ¬ ReflTransGen F u t
    intro reach
    have all (b : V) (p : ReflTransGen F t b) : b ∈ T z := by
      induction p with
      | refl => exact ht
      | @tail a b h e ih =>
        exact ReflTransGen.tail ih ⟨e,fun he => ext z hz (he.1 ▸ reach.trans h)⟩
    exact fail z hz (all u (return_path hc hbc t))
  · intro z hz t ht hne
    refine Set.disjoint_left.mpr ?_
    intro a ha hb
    have both (b : V) (p : ReflTransGen F a b) : b ∈ T z ∧ b ∈ T t := by
      induction p with
      | refl => exact ⟨ha,hb⟩
      | @tail b c _ e ih =>
        have ne : c ≠ y := by
          rintro rfl
          have h₁ := close z b ih.1 _ (noY z hz) e.1
          have h₂ := close t b ih.2 _ (noY t ht) e.1
          exact hne ((h₁.resolve_left e.2).1.symm.trans (h₂.resolve_left e.2).1)
        exact ⟨keep z _ _ ih.1 e ne,keep t _ _ ih.2 e ne⟩
    exact fail z hz (both u (return_path hc hbc a)).1

end

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H2_R1.H1 := by
  rintro ⟨k₁,h₁⟩ ⟨k₂,h₂⟩
  refine ⟨max 1 (max k₁ k₂), ?_⟩
  intro V inst D w m label hkw hm hwm he adv ho hi ht hs common u v _
  classical
  let reach (A : Set (V × V)) := {x | ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ A) u x}
  let pairs := {A : Set (V × V) | ∃ I, IsOutBranching D u A ∧ IsInBranching D u I ∧ Disjoint A I}
  have hp : pairs.Nonempty := common u
  obtain ⟨B,hB,hmax⟩ := pairs.toFinite.toFinset.exists_max_image
    (fun A => (reach A).ncard) (by
      obtain ⟨A,hA⟩ := hp
      exact ⟨A,(Set.Finite.mem_toFinset _).mpr hA⟩)
  obtain ⟨C,hb,hc,hbc⟩ := (Set.Finite.mem_toFinset _).mp hB
  have mx : ∀ A I, IsOutBranching D u A → IsInBranching D u I → Disjoint A I →
      (reach A).ncard ≤ (reach B).ncard :=
    fun A I ha hi' hd => hmax A ((Set.Finite.mem_toFinset _).mpr ⟨I,ha,hi',hd⟩)
  refine ⟨B,C,hb,hc,hbc,Or.inr ?_⟩
  by_contra! h
  have wide : ∀ j, w ≤ {t | label t = j ∧ t ∉ reach B}.ncard := by
    intro j
    have hj : w-1 < {t | label t = j ∧ t ∉ reach B}.ncard := h j
    omega
  obtain ⟨x,y,hx,hy,hxy,hn⟩ :=
    h₁ V D w m label (by omega) hm hwm he adv ho hi ht hs common u B C hb hc hbc mx wide
  let I := {z | z ∉ reach B ∧ D.Adj z y ∧
    ReflTransGen (fun a b => (a,b) ∈ B ∧ b ≠ y) u z}
  obtain ⟨T,hts,hdis⟩ := regions (y := y) hs hc hbc I (fun _ hz => hz.1)
    (fun _ hz => blocked hb hc hbc mx hx hy hxy hz.1 hz.2.1 hz.2.2)
  exact hn.not_gt
    (h₂ V D w m label (by omega) hm hwm he adv ho hi ht hs common u B C hb hc hbc
      mx wide x y hx hy hxy I T hts hdis)

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H2_R1_H1_R1
