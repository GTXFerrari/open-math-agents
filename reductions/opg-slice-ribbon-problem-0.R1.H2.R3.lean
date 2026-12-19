import OMAReductions.R_opg_slice_ribbon_problem_0_R1

-- Reduction opg-slice-ribbon-problem-0.R1.H2.R3 of step opg-slice-ribbon-problem-0.R1.H2
-- Credit: @GTXFerrari

/-!
# Reducing the smooth slice-ribbon problem to a countable class of boundaries

Take rational polynomial approximations to a parametrized disk in the
compact-open C¹ topology. The normalized restrictions to the boundary
give a countable family of models. Only the boundary is approximated
for topological purposes. There is no convergence assumption on the
unknown ribbon disks and no change of the given knot in the conclusion.

The main point is move_boundary. A smooth left inverse of the disk is
obtained by projecting to tangent coordinates, applying local inversion,
and gluing by a smooth partition of unity. Pull the displacements back
by this inverse, cut off near zero and infinity, and restore each radius.
The resulting ambient maps converge to the identity with their first
derivatives. For all large indices they have smooth global inverses.
Thus both the given disk and any returned ribbon disk can be transported
without changing their radial height anywhere.

H1 is purely analytic. For a route, apply Theorem 6.7 of A. Fellhauer,
Approximation of smooth functions using Bernstein polynomials in
multiple variables, arXiv 1609.01940, on a rescaled box, then approximate
the finitely many real coefficients and their contributions in C¹ by
rational ones. H2 is the knot-theoretic part. Neither is assumed proved.

The original radial formulation and the Morse hypothesis come from the
statement and its first reduction by @gdyan2022.
-/

open scoped ContDiff Topology NNReal Manifold
open Function Set Filter Metric
open OMA.S_opg_slice_ribbon_problem_0

namespace OMA.R_opg_slice_ribbon_problem_0_R1_H2_R3


/-- Independent approximation problem in two real variables. On each
closed ball approximate a smooth map and its derivative by the same
four polynomials with rational coefficients. -/
def H1 : Prop := ∀ f : Euclidean 2 → Euclidean 4, ContDiff ℝ ∞ f →
    ∀ n : ℕ, ∃ p : Fin 4 → MvPolynomial (Fin 2) ℚ,
    let P := fun x : Euclidean 2 =>
      (WithLp.toLp 2 fun j : Fin 4 => MvPolynomial.aeval (fun i => x i) (p j) : Euclidean 4)
    ∀ x, ‖x‖ ≤ (n : ℝ) →
      ‖P x - f x‖ ≤ 1 / ((n : ℝ)+1) ∧
      ‖fderiv ℝ P x - fderiv ℝ f x‖ ≤ 1 / ((n : ℝ)+1)

/-- A countable collection of boundary values, allowing arbitrary
smooth fillings. The polynomials only parametrize the boundary up to
normalization. No polynomial condition is put on any disk. -/
def H2 : Prop := ∀ p : Fin 4 → MvPolynomial (Fin 2) ℚ,
    let P := fun x : Euclidean 2 =>
      (WithLp.toLp 2 fun j : Fin 4 => MvPolynomial.aeval (fun i => x i) (p j) : Euclidean 4)
    let K := (fun x => NormedSpace.normalize (P x)) '' BoundaryCircle
    (∀ x ∈ BoundaryCircle, P x ≠ 0) →
    (∃ f : Euclidean 2 → Euclidean 4, IsSliceDisk f ∧ f '' BoundaryCircle = K ∧
      ∀ x ∈ ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f) x = 0 →
        Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)) →
    ∃ g : Euclidean 2 → Euclidean 4,
      IsSliceDisk g ∧ g '' BoundaryCircle = K ∧ IsRibbonPosition g

/-- A local inverse of a smooth self-map is smooth at every point where
the derivative at the preimage is injective. -/
lemma smooth_symm {d : ℕ} (e : OpenPartialHomeomorph (Euclidean d) (Euclidean d))
    (he : ContDiff ℝ ∞ e) (y : Euclidean d) (hy : y ∈ e.target)
    (hinj : Injective (fderiv ℝ e (e.symm y))) :
    ContDiffAt ℝ ∞ e.symm y := by
  let L := fderiv ℝ e (e.symm y)
  have bij : Bijective L.toLinearMap :=
    ⟨hinj,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj⟩
  let A := (LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv
  have der : HasFDerivAt e (A : Euclidean d →L[ℝ] Euclidean d) (e.symm y) :=
    (he.differentiable (by simp) _).hasFDerivAt
  exact e.contDiffAt_symm hy der he.contDiffAt

/-- A parameter chart for the immersed disk near a point. First project
the ambient space onto a linear left inverse of the differential. -/
lemma local_chart (f : Euclidean 2 → Euclidean 4) (hf : ContDiff ℝ ∞ f)
    (x : Euclidean 2) (hx : Injective (fderiv ℝ f x)) :
    ∃ (v : Euclidean 4 → Euclidean 2) (U : Set (Euclidean 2)), IsOpen U ∧ x ∈ U ∧
      (∀ z ∈ U, v (f z) = z) ∧ ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ v y := by
  let D := fderiv ℝ f x
  obtain ⟨l,le⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hx)
  let L := l.toContinuousLinearMap
  let g := L ∘ f
  have hg : ContDiff ℝ ∞ g := L.contDiff.comp hf
  have dg : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ (Euclidean 2) :
      Euclidean 2 →L[ℝ] Euclidean 2) x := by
    have eq : L.comp D = ContinuousLinearMap.id ℝ (Euclidean 2) := by
      apply ContinuousLinearMap.ext
      intro z
      exact DFunLike.congr_fun le z
    change HasFDerivAt g (ContinuousLinearMap.id ℝ (Euclidean 2)) x
    rw [← eq]
    exact L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  let e := ContDiffAt.toOpenPartialHomeomorph g hg.contDiffAt dg (by simp)
  have coe : (e : Euclidean 2 → Euclidean 2) = g := rfl
  have atx : x ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hg.contDiffAt dg _
  have inTarget : L (f x) ∈ e.target := e.map_source atx
  have back : e.symm (L (f x)) = x := e.left_inv atx
  have ce : ContinuousAt (fun y => e.symm (L y)) (f x) :=
    (e.continuousAt_symm inTarget).comp L.continuous.continuousAt
  have cc := (hg.continuous_fderiv (by simp)).continuousAt.comp ce
  have start : Injective (fderiv ℝ g (e.symm (L (f x)))) := by
    rw [back,dg.fderiv]
    exact injective_id
  have good : ∀ᶠ y in 𝓝 (f x), Injective (fderiv ℝ g (e.symm (L y))) :=
    cc.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem start)
  refine ⟨e.symm ∘ L,e.source,e.open_source,atx,fun z hz => e.left_inv hz,?_⟩
  have tar : ∀ᶠ y in 𝓝 (f x), L y ∈ e.target :=
    L.continuous.continuousAt.eventually (e.open_target.eventually_mem inTarget)
  filter_upwards [good,tar] with y hy hty
  exact (smooth_symm e (by rw [coe]; exact hg) _ hty hy).comp y L.contDiff.contDiffAt

/-- A left inverse on the closed disk, smooth on all of ambient space.
Compactness keeps other parts of the disk away from a local chart.
The possible values of the inverse at each point are convex, so the
local choices glue by a smooth partition of unity. -/
lemma smooth_retraction (f : Euclidean 2 → Euclidean 4) (hf : IsSliceDisk f) :
    ∃ v : Euclidean 4 → Euclidean 2, ContDiff ℝ ∞ v ∧ ∀ x ∈ UnitDisk, v (f x) = x := by
  let t : Euclidean 4 → Set (Euclidean 2) := fun y => {z | ∀ x ∈ UnitDisk, f x = y → z = x}
  have cv (y : Euclidean 4) : Convex ℝ (t y) := by
    intro a ha b hb c d _ _ cd x hx eq
    rw [ha x hx eq,hb x hx eq,←add_smul,cd,one_smul]
  have compact : IsCompact UnitDisk := isCompact_closedBall _ _
  have charts (y : Euclidean 4) :
      ∃ v : Euclidean 4 → Euclidean 2, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ v z ∧ v z ∈ t z := by
    by_cases h : y ∈ f '' UnitDisk
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨v,U,op,xu,inv,sm⟩ := local_chart f hf.1 x (hf.2.2 x hx).1
      have far : f x ∉ f '' (UnitDisk \ U) := by
        rintro ⟨z,⟨hz,no⟩,eq⟩
        exact no ((hf.2.1 hz hx eq).symm ▸ xu)
      have away := ((compact.diff op).image hf.1.continuous).isClosed.isOpen_compl.eventually_mem far
      refine ⟨v,?_⟩
      filter_upwards [sm,away] with z sz az
      refine ⟨sz,?_⟩
      rintro w hw rfl
      apply inv
      by_contra out
      exact az ⟨w,⟨hw,out⟩,rfl⟩
    · have away := (compact.image hf.1.continuous).isClosed.isOpen_compl.eventually_mem h
      refine ⟨fun _ => 0,?_⟩
      filter_upwards [away] with z az
      exact ⟨contDiffAt_const,fun w hw eq => (az ⟨w,hw,eq⟩).elim⟩
  have loc (y : Euclidean 4) :
      ∃ U ∈ 𝓝 y, ∃ v : Euclidean 4 → Euclidean 2, ContDiffOn ℝ ∞ v U ∧ ∀ z ∈ U, v z ∈ t z := by
    obtain ⟨v,hv⟩ := charts y
    exact ⟨_,hv,v,fun z hz => hz.1.contDiffWithinAt,fun z hz => hz.2⟩
  obtain ⟨v,hv⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, Euclidean 4) (n := ⊤) cv (by
      intro y
      obtain ⟨U,hu,w,hw,mem⟩ := loc y
      exact ⟨U,hu,w,contMDiffOn_iff_contDiffOn.mpr hw,mem⟩)
  exact ⟨v,contMDiff_iff_contDiff.mp v.contMDiff,fun x hx => hv (f x) x hx rfl⟩

/-- The uniform derivative bound gives a global homeomorphism by
the quantitative inverse theorem. Its inverse is smooth pointwise. -/
lemma ambient_equiv (T : Euclidean 4 → Euclidean 4) (ht : ContDiff ℝ ∞ T)
    (small : ∀ x, ‖fderiv ℝ T x - ContinuousLinearMap.id ℝ (Euclidean 4)‖ < 1/2) :
    ∃ e : Euclidean 4 ≃ₜ Euclidean 4, (e : Euclidean 4 → Euclidean 4) = T ∧
      ContDiff ℝ ∞ e.symm := by
  let I := ContinuousLinearEquiv.refl ℝ (Euclidean 4)
  have approx : ApproximatesLinearOn T (I : Euclidean 4 →L[ℝ] Euclidean 4)
      univ (1/2 : ℝ≥0) := by
    intro y _ x _
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ => ht.differentiable (by simp) x) (fun x _ => (small x).le)
      (convex_univ : Convex ℝ (univ : Set (Euclidean 4))) (mem_univ x) (mem_univ y)
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using! h
  have half : (1/2 : ℝ≥0) < ‖(I.symm : Euclidean 4 →L[ℝ] Euclidean 4)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ (Euclidean 4)‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id,inv_one]
    norm_num
  let e := approx.toHomeomorph T (.inr half)
  have inj (x : Euclidean 4) : Injective (fderiv ℝ T x) := by
    intro a b eq
    by_contra ne
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have hb := (fderiv ℝ T x - ContinuousLinearMap.id ℝ (Euclidean 4)).le_opNorm (a-b)
    rw [sub_apply, map_sub, eq, sub_self, ContinuousLinearMap.id_apply,
      zero_sub,norm_neg] at hb
    nlinarith [small x]
  refine ⟨e,rfl,?_⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  exact smooth_symm e.toOpenPartialHomeomorph ht y (mem_univ y) (inj _)

/-- Compactness turns local estimates uniform for a tail of a sequence. -/
lemma uniform_tail {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    (P : ℕ → X → Prop)
    (localP : ∀ x ∈ s, ∀ᶠ w : ℕ × X in atTop ×ˢ 𝓝 x, P w.1 w.2) :
    ∀ᶠ n in atTop, ∀ x ∈ s, P n x := by
  apply hs.induction_on (p := fun t => ∀ᶠ n in atTop, ∀ x ∈ t, P n x)
  · simp
  · intro a b sub hb
    exact hb.mono (fun _ h x hx => h x (sub hx))
  · intro a b ha hb
    filter_upwards [ha,hb] with n hn hm x hx
    exact hx.elim (hn x) (hm x)
  · intro x hx
    obtain ⟨pa,ha,pb,hb,imp⟩ := eventually_prod_iff.mp (localP x hx)
    exact ⟨{y | pb y},mem_nhdsWithin_of_mem_nhds hb,ha.mono (fun _ hn _ hy => imp hn hy)⟩

/-- Composition is continuous jointly in the two linear maps. -/
lemma comp_limit {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {A : ι → F →L[ℝ] G} {B : ι → E →L[ℝ] F} {a : F →L[ℝ] G} {b : E →L[ℝ] F}
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => (A i).comp (B i)) l (𝓝 (a.comp b)) := by
  have c : Continuous (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  exact (c.tendsto (a,b)).comp (ha.prodMk_nhds hb)

/-- Pull the approximating maps back by v and keep the ambient point as
the first coordinate. This is convergence of both the maps and their
derivatives, with the argument varying as well as the index. -/
lemma graph_limit (v : Euclidean 4 → Euclidean 2) (hv : ContDiff ℝ ∞ v)
    (f : Euclidean 2 → Euclidean 4) (hf : ContDiff ℝ ∞ f)
    (P : ℕ → Euclidean 2 → Euclidean 4) (hp : ∀ n, ContDiff ℝ ∞ (P n))
    (conv : ∀ y : Euclidean 2,
      Tendsto (fun w : ℕ × Euclidean 2 => P w.1 w.2) (atTop ×ˢ 𝓝 y) (𝓝 (f y)) ∧
      Tendsto (fun w : ℕ × Euclidean 2 => fderiv ℝ (P w.1) w.2)
        (atTop ×ˢ 𝓝 y) (𝓝 (fderiv ℝ f y))) (x : Euclidean 4) :
    let J := fun (p : Euclidean 2 → Euclidean 4) (z : Euclidean 4) => (z,p (v z))
    Tendsto (fun w : ℕ × Euclidean 4 => J (P w.1) w.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (J f x)) ∧
    Tendsto (fun w : ℕ × Euclidean 4 => fderiv ℝ (J (P w.1)) w.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ (J f) x)) := by
  intro J
  let L : Filter (ℕ × Euclidean 4) := atTop ×ˢ 𝓝 x
  have proj : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have point : Tendsto (fun w : ℕ × Euclidean 4 => (w.1,v w.2)) L
      (atTop ×ˢ 𝓝 (v x)) :=
    tendsto_fst.prodMk ((hv.continuous.tendsto _).comp proj)
  refine ⟨proj.prodMk_nhds ((conv (v x)).1.comp point),?_⟩
  let I := ContinuousLinearMap.id ℝ (Euclidean 4)
  have deriv (p : Euclidean 2 → Euclidean 4) (h : ContDiff ℝ ∞ p) (z : Euclidean 4) :
      fderiv ℝ (J p) z = I.prod ((fderiv ℝ p (v z)).comp (fderiv ℝ v z)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk
      (((h.differentiable (by simp) (v z)).hasFDerivAt).comp z
        (hv.differentiable (by simp) z).hasFDerivAt)).fderiv
  have hd := comp_limit ((conv (v x)).2.comp point)
    (((hv.continuous_fderiv (by simp)).tendsto x).comp proj)
  have pr : Continuous (fun B : Euclidean 4 →L[ℝ] Euclidean 4 => I.prod B) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk continuous_id)
  rw [deriv f hf]
  simp_rw [fun n => deriv (P n) (hp n)]
  exact (pr.tendsto _).comp hd

/-- Replace the displaced vectors on the unit sphere by their normalized
directions. A cutoff makes this construction the identity near zero and
outside a fixed compact ball. The only smoothness required is near the
graph of the original data g. -/
lemma sphere_correction (g : Euclidean 4 → Euclidean 4) (hg : ContDiff ℝ ∞ g) :
    ∃ F : Euclidean 4 × Euclidean 4 → Euclidean 4,
      (∀ x, F (x,g x) = x) ∧
      (∀ x y, 2 < ‖x‖ → F (x,y) = x) ∧
      (∀ x y, ‖x‖ = 1 → g x = x → F (x,y) = NormedSpace.normalize y) ∧
      ∀ x, ∀ᶠ z in 𝓝 (x,g x), ContDiffAt ℝ ∞ F z ∧ ‖F z‖ = ‖z.1‖ := by
  let bump : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let b := fun x : Euclidean 4 => bump (‖x‖^2)
  have bs : ContDiff ℝ ∞ b := bump.contDiff.comp (contDiff_id.norm_sq ℝ)
  have one (x : Euclidean 4) (h : ‖x‖ = 1) : b x = 1 := by
    apply bump.one_of_mem_closedBall
    rw [h,one_pow]
    exact mem_closedBall_self bump.rIn_pos.le
  have off (x : Euclidean 4) (h : ‖x‖ < 1/2 ∨ 2 < ‖x‖) : b x = 0 := by
    apply bump.zero_of_le_dist
    rw [Real.dist_eq]
    change 1/2 ≤ |‖x‖^2 - 1|
    rcases h with h|h
    · exact le_trans (by nlinarith [norm_nonneg x]) (neg_le_abs _)
    · exact le_trans (by nlinarith) (le_abs_self _)
  let u := fun z : Euclidean 4 × Euclidean 4 => z.1 + b z.1 • (z.2 - g z.1)
  let F := fun z : Euclidean 4 × Euclidean 4 => ‖z.1‖ • NormedSpace.normalize (u z)
  have us : ContDiff ℝ ∞ u :=
    contDiff_fst.add ((bs.comp contDiff_fst).smul (contDiff_snd.sub (hg.comp contDiff_fst)))
  have same (z : Euclidean 4 × Euclidean 4) (h : u z = z.1) : F z = z.1 := by
    unfold F
    rw [h,NormedSpace.norm_smul_normalize]
  have zero (z : Euclidean 4 × Euclidean 4) (h : ‖z.1‖ < 1/2 ∨ 2 < ‖z.1‖) :
      F z = z.1 := same _ (by simp [u,off _ h])
  refine ⟨F,fun x => same (x,g x) (by simp [u]),fun x y h => zero (x,y) (.inr h),?_,?_⟩
  · intro x y hx gx
    have byx : u (x,y) = y := by simp [u,one x hx,gx]
    change ‖x‖ • NormedSpace.normalize (u (x,y)) = _
    rw [byx,hx,one_smul]
  intro x
  by_cases h : x = 0
  · subst x
    have near : IsOpen {z : Euclidean 4 × Euclidean 4 | ‖z.1‖ < 1/2} :=
      isOpen_lt (continuous_fst.norm) continuous_const
    filter_upwards [near.eventually_mem (show (0,g 0) ∈ _ by simp)] with z hz
    have eq : F =ᶠ[𝓝 z] Prod.fst :=
      (near.eventually_mem hz).mono fun w hw => zero w (.inl hw)
    exact ⟨contDiffAt_fst.congr_of_eventuallyEq eq,congrArg norm eq.eq_of_nhds⟩
  have hx : (x,g x).1 ≠ 0 := h
  have hu : u (x,g x) ≠ 0 := by simpa [u] using h
  filter_upwards [continuous_fst.continuousAt.eventually_ne hx,
    us.continuous.continuousAt.eventually_ne hu] with z h1 h2
  constructor
  · exact (contDiffAt_fst.norm ℝ h1).smul
      (((us.contDiffAt.norm ℝ h2).inv (norm_ne_zero_iff.mpr h2)).smul us.contDiffAt)
  · unfold F
    rw [norm_smul,NormedSpace.norm_normalize h2,Real.norm_of_nonneg (norm_nonneg _),mul_one]

/-- Uniform control of the corrected maps. The two limits at a point
allow the argument to vary. Their composition is evaluated at the
unperturbed graph, where the corrected map is the identity. -/
lemma corrected_sequence
    (g : Euclidean 4 → Euclidean 4) (hg : ContDiff ℝ ∞ g)
    (G : ℕ → Euclidean 4 → Euclidean 4) (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (F : Euclidean 4 × Euclidean 4 → Euclidean 4)
    (base : ∀ x, F (x,g x) = x)
    (outside : ∀ x y, 2 < ‖x‖ → F (x,y) = x)
    (near : ∀ x, ∀ᶠ z in 𝓝 (x,g x), ContDiffAt ℝ ∞ F z ∧ ‖F z‖ = ‖z.1‖)
    (conv : ∀ x : Euclidean 4,
      let J := fun (p : Euclidean 4 → Euclidean 4) (z : Euclidean 4) => (z,p z)
      Tendsto (fun w : ℕ × Euclidean 4 => J (G w.1) w.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (J g x)) ∧
      Tendsto (fun w : ℕ × Euclidean 4 => fderiv ℝ (J (G w.1)) w.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ (J g) x))) :
    let T := fun (n : ℕ) (x : Euclidean 4) => F (x,G n x)
    ∀ᶠ n in atTop, ContDiff ℝ ∞ (T n) ∧ (∀ x, ‖T n x‖ = ‖x‖) ∧
      ∀ x, ‖fderiv ℝ (T n) x - ContinuousLinearMap.id ℝ (Euclidean 4)‖ < 1/2 := by
  intro T
  let J := fun (p : Euclidean 4 → Euclidean 4) (z : Euclidean 4) => (z,p z)
  let I := ContinuousLinearMap.id ℝ (Euclidean 4)
  let Q := fun n x => ContDiffAt ℝ ∞ (T n) x ∧ ‖T n x‖ = ‖x‖ ∧
    ‖fderiv ℝ (T n) x - I‖ < 1/2
  have jg : ContDiff ℝ ∞ (J g) := contDiff_id.prodMk hg
  have jG (n : ℕ) : ContDiff ℝ ∞ (J (G n)) := contDiff_id.prodMk (hG n)
  have loc (x : Euclidean 4) : ∀ᶠ w : ℕ × Euclidean 4 in atTop ×ˢ 𝓝 x, Q w.1 w.2 := by
    obtain ⟨val,der⟩ := conv x
    have sm : ContDiffAt ℝ ∞ F (J g x) := (near x).self_of_nhds.1
    have dc : ContinuousAt (fderiv ℝ F) (J g x) :=
      (sm.fderiv_right (m := 0) (by simp)).continuousAt
    have idcomp : (fderiv ℝ F (J g x)).comp (fderiv ℝ (J g) x) = I := by
      rw [← fderiv_comp x (sm.differentiableAt (by simp)) (jg.differentiable (by simp) x)]
      have eq : F ∘ J g = id := funext base
      rw [eq,fderiv_id]
    have lim := comp_limit (dc.tendsto.comp val) der
    rw [idcomp] at lim
    have close := lim.eventually (Metric.ball_mem_nhds I (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [val.eventually (near x),close] with w hz hw
    have atz : ContDiffAt ℝ ∞ F (J (G w.1) w.2) := hz.1
    refine ⟨atz.comp w.2 (jG w.1).contDiffAt,hz.2,?_⟩
    change ‖fderiv ℝ (F ∘ J (G w.1)) w.2 - I‖ < 1/2
    rw [fderiv_comp _ (atz.differentiableAt (by simp)) ((jG w.1).differentiable (by simp) _)]
    exact (dist_eq_norm _ I) ▸ (Metric.mem_ball.mp hw)
  have tail := uniform_tail (isCompact_closedBall (0 : Euclidean 4) 2) Q (fun x _ => loc x)
  filter_upwards [tail] with n hn
  have all (x : Euclidean 4) : Q n x := by
    by_cases h : x ∈ closedBall (0 : Euclidean 4) 2
    · exact hn x h
    have far : 2 < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr h)
    have eq : T n =ᶠ[𝓝 x] id :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds far)).mono
        fun z hz => outside z _ hz
    refine ⟨contDiffAt_id.congr_of_eventuallyEq eq,congrArg norm eq.eq_of_nhds,?_⟩
    rw [eq.fderiv_eq,fderiv_id]
    simp [I]
  exact ⟨contDiff_iff_contDiffAt.mpr (fun x => (all x).1),fun x => (all x).2.1,
    fun x => (all x).2.2⟩

/-- A sufficiently good smooth approximation of a parametrized disk
on compact sets can be normalized on the boundary by a smooth ambient
change of coordinates preserving all spheres. No uniform choice of a
collar for the unknown ribbon filling is required. -/
lemma move_boundary (f : Euclidean 2 → Euclidean 4) (hf : IsSliceDisk f)
    (P : ℕ → Euclidean 2 → Euclidean 4) (hp : ∀ n, ContDiff ℝ ∞ (P n))
    (conv : ∀ y : Euclidean 2,
      Tendsto (fun w : ℕ × Euclidean 2 => P w.1 w.2) (atTop ×ˢ 𝓝 y) (𝓝 (f y)) ∧
      Tendsto (fun w : ℕ × Euclidean 2 => fderiv ℝ (P w.1) w.2)
        (atTop ×ˢ 𝓝 y) (𝓝 (fderiv ℝ f y))) :
    ∀ᶠ n in atTop, ∃ e : Euclidean 4 ≃ₜ Euclidean 4,
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ (∀ x, ‖e x‖ = ‖x‖) ∧
      (∀ x ∈ BoundaryCircle, P n x ≠ 0 ∧ e (f x) = NormedSpace.normalize (P n x)) := by
  obtain ⟨v,hv,ret⟩ := smooth_retraction f hf
  let g := f ∘ v
  let G := fun n => P n ∘ v
  have hg : ContDiff ℝ ∞ g := hf.1.comp hv
  have hG (n : ℕ) : ContDiff ℝ ∞ (G n) := (hp n).comp hv
  obtain ⟨F,base,outside,unit,near⟩ := sphere_correction g hg
  let T := fun n x => F (x,G n x)
  have small := corrected_sequence g hg G hG F base outside near (graph_limit v hv f hf.1 P hp conv)
  filter_upwards [small] with n hn
  obtain ⟨e,eq,inv⟩ := ambient_equiv (T n) hn.1 hn.2.2
  have sphere (x : Euclidean 4) : ‖e x‖ = ‖x‖ := by rw [eq]; exact hn.2.1 x
  refine ⟨e,by rw [eq]; exact hn.1,inv,sphere,?_⟩
  intro x hx
  have xd : x ∈ UnitDisk := sphere_subset_closedBall hx
  have one := (hf.2.2 x xd).2.2.1.mpr hx
  have fix : g (f x) = f x := congrArg f (ret x xd)
  have map : e (f x) = NormedSpace.normalize (P n x) := by
    rw [eq]
    change F (f x,P n (v (f x))) = _
    rw [ret x xd,unit (f x) _ one fix]
  refine ⟨?_,map⟩
  intro z
  have h : ‖e (f x)‖ = 1 := (sphere _).trans one
  rw [map,z] at h
  simp [NormedSpace.normalize] at h

/-- Ambient transport preserves the entire radial function. The
derivative of the inverse supplies injectivity of the differential. -/
lemma transport_disk (e : Euclidean 4 ≃ₜ Euclidean 4)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hn : ∀ x, ‖e x‖ = ‖x‖)
    (f : Euclidean 2 → Euclidean 4) (hf : IsSliceDisk f) :
    IsSliceDisk (e ∘ f) ∧ radialHeight (e ∘ f) = radialHeight f := by
  have same : radialHeight (e ∘ f) = radialHeight f := by
    funext x
    simp only [radialHeight,comp_apply,hn]
  have back : e.symm ∘ (e ∘ f) = f := by funext x; simp
  have smooth := he.comp hf.1
  refine ⟨⟨smooth,e.injective.injOn.comp hf.2.1 (mapsTo_univ _ _),?_⟩,same⟩
  intro x hx
  obtain ⟨imm,inside,bound,reg⟩ := hf.2.2 x hx
  refine ⟨?_,?_,?_,?_⟩
  · have h : (fderiv ℝ e.symm ((e ∘ f) x)).comp (fderiv ℝ (e ∘ f) x) = fderiv ℝ f x := by
      rw [← fderiv_comp _ (hi.differentiable (by simp) _)
        (smooth.differentiable (by simp) _),back]
    intro a b eq
    apply imm
    rw [←h,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,eq]
  · simpa only [comp_apply,hn] using inside
  · simpa only [comp_apply,hn] using bound
  · rw [same]
    exact reg

lemma smooth_poly (p : Fin 4 → MvPolynomial (Fin 2) ℚ) :
    ContDiff ℝ ∞ (fun x : Euclidean 2 =>
      (WithLp.toLp 2 fun j : Fin 4 => MvPolynomial.aeval (fun i => x i) (p j) : Euclidean 4)) := by
  apply (contDiff_piLp 2).mpr
  intro j
  change ContDiff ℝ ∞ (fun x : Euclidean 2 => MvPolynomial.aeval (fun i => x i) (p j))
  induction p j using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact contDiff_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact ha.mul (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) i).contDiff

lemma countable_models :
    (Set.range (fun p : Fin 4 → MvPolynomial (Fin 2) ℚ =>
      let P := fun x : Euclidean 2 =>
        (WithLp.toLp 2 fun j : Fin 4 => MvPolynomial.aeval (fun i => x i) (p j) : Euclidean 4)
      (fun x => NormedSpace.normalize (P x)) '' BoundaryCircle)).Countable := by
  have : Countable (MvPolynomial (Fin 2) ℚ) :=
    Function.Injective.countable (f := fun p : MvPolynomial (Fin 2) ℚ => AddMonoidAlgebra.coeff p)
      (fun _ _ h => congrArg AddMonoidAlgebra.ofCoeff h)
  exact Set.countable_range _

/-- Expanding balls eventually contain a whole neighborhood of any
fixed point, so uniform error on them controls moving arguments. -/
lemma moving_limit {E : Type*} [NormedAddCommGroup E]
    (g : Euclidean 2 → E) (hg : Continuous g) (G : ℕ → Euclidean 2 → E)
    (approx : ∀ n : ℕ, ∀ x, ‖x‖ ≤ (n : ℝ) → ‖G n x - g x‖ ≤ 1 / ((n : ℝ)+1))
    (x : Euclidean 2) :
    Tendsto (fun w : ℕ × Euclidean 2 => G w.1 w.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  let L : Filter (ℕ × Euclidean 2) := atTop ×ˢ 𝓝 x
  have proj : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have idx : Tendsto Prod.fst L atTop := tendsto_fst
  have far : Tendsto (fun w : ℕ × Euclidean 2 => (w.1 : ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.comp idx
  have bound : ∀ᶠ w in L, ‖w.2‖ ≤ (w.1 : ℝ) := by
    have hi := far.eventually (eventually_ge_atTop (‖x‖+1))
    have lo := (continuous_norm.continuousAt.tendsto.comp proj).eventually
      (gt_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith))
    filter_upwards [hi,lo] with w a b
    exact le_trans (le_of_lt b) a
  have zero : Tendsto (fun w : ℕ × Euclidean 2 => G w.1 w.2 - g w.2) L (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_one_div_add_atTop_nhds_zero_nat.comp idx)
    exact bound.mono fun w hw => approx _ _ hw
  have total := zero.add ((hg.tendsto x).comp proj)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using total

/-- From arbitrary smooth data to one rational polynomial model.
The approximation is only used to change coordinates at the boundary. -/
lemma polynomial_model (a : H1) (f : Euclidean 2 → Euclidean 4) (hf : IsSliceDisk f) :
    ∃ (p : Fin 4 → MvPolynomial (Fin 2) ℚ) (e : Euclidean 4 ≃ₜ Euclidean 4),
      let P := fun x : Euclidean 2 =>
        (WithLp.toLp 2 fun j : Fin 4 => MvPolynomial.aeval (fun i => x i) (p j) : Euclidean 4)
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ (∀ x, ‖e x‖ = ‖x‖) ∧
      ∀ x ∈ BoundaryCircle, P x ≠ 0 ∧ e (f x) = NormedSpace.normalize (P x) := by
  choose p bound using a f hf.1
  let P := fun (n : ℕ) (x : Euclidean 2) =>
    (WithLp.toLp 2 fun j : Fin 4 => MvPolynomial.aeval (fun i => x i) (p n j) : Euclidean 4)
  have move := move_boundary f hf P (fun n => smooth_poly (p n)) (by
    intro y
    exact ⟨moving_limit f hf.1.continuous P (fun n x hx => (bound n x hx).1) y,
      moving_limit (fderiv ℝ f) (hf.1.continuous_fderiv (by simp))
        (fun n => fderiv ℝ (P n)) (fun n x hx => (bound n x hx).2) y⟩)
  obtain ⟨n,e,h⟩ := move.exists
  exact ⟨p n,e,h⟩

theorem main : H1 → H2 → OMA.R_opg_slice_ribbon_problem_0_R1.H2 := by
  rintro approx topological K _ ⟨f,hf,boundary,morse⟩
  obtain ⟨p,e,he,hi,hn,on_circle⟩ := polynomial_model approx f hf
  let P := fun x : Euclidean 2 =>
      (WithLp.toLp 2 fun j : Fin 4 => MvPolynomial.aeval (fun i => x i) (p j) : Euclidean 4)
  let L := (fun x => NormedSpace.normalize (P x)) '' BoundaryCircle
  have bdy : (e ∘ f) '' BoundaryCircle = L :=
    EqOn.image_eq (fun x hx => (on_circle x hx).2)
  obtain ⟨disk,height⟩ := transport_disk e he hi hn f hf
  have has : ∀ x ∈ ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight (e ∘ f)) x = 0 →
      Injective (fderiv ℝ (fderiv ℝ (radialHeight (e ∘ f))) x) := by
    rw [height]
    exact morse
  obtain ⟨g,hg,curve,ribbon⟩ := topological p (fun x hx => (on_circle x hx).1)
    ⟨e ∘ f,disk,bdy,has⟩
  have invnorm (x : Euclidean 4) : ‖e.symm x‖ = ‖x‖ := by
    simpa only [e.apply_symm_apply] using (hn (e.symm x)).symm
  obtain ⟨disk',height'⟩ := transport_disk e.symm hi he invnorm g hg
  refine ⟨e.symm ∘ g,disk',?_,?_⟩
  · have eq : g '' BoundaryCircle = (e ∘ f) '' BoundaryCircle := curve.trans bdy.symm
    rw [Set.image_comp,eq,Set.image_comp,boundary]
    exact Function.LeftInverse.image_image e.left_inv K
  · unfold IsRibbonPosition
    rw [height']
    exact ribbon

end OMA.R_opg_slice_ribbon_problem_0_R1_H2_R3
